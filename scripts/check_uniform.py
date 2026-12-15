"""Peel actual incidence lists. Enumerate both definitions of hypertruss."""
from collections import defaultdict
from itertools import combinations, product

from check_caps import labels
from check_time_events import wiring
from uniform_hosts import core, simplex, intersection, complete


def simplices(H):
    # Any (r+1)-clique is formed by two r-faces sharing r-1 vertices.
    by_face = defaultdict(list)
    for e in H:
        for x in e:
            by_face[e-{x}].append(x)
    for f, row in by_face.items():
        for a, b in combinations(row, 2):
            if max(a, b) < min(f):
                U = f | {a, b}
                family = {U-{x} for x in U}
                if family <= H:
                    yield family


def triangles(H):
    # Only inspect consecutive vertices in the intersection graph.
    ids = list(H)
    star = defaultdict(set)
    for i, e in enumerate(ids):
        for x in e:
            star[x].add(i)
    for i, e in enumerate(ids):
        adj = set().union(*(star[x] for x in e))
        for j in adj:
            if j <= i:
                continue
            g = ids[j]
            for x in g-e:
                for l in star[x] & adj:
                    if l > j and not e & g & ids[l] and x == min(g & ids[l]):
                        yield {e, g, ids[l]}


def local_delta(H, E):
    """Only the inclusions touching E matter. H is the post snapshot."""
    r = len(E)
    candidates = set().union(*(g-E for g in H if len(g & E) == r-1))
    def good(S):
        return all(frozenset(t) in H for t in combinations(S, r))
    ext = [x for x in candidates if good(E | {x})]
    born = set()
    for i in range(len(ext)+1):
        for more in combinations(ext, i):
            S = E.union(more)
            if good(S) and not any(good(S | {x}) for x in ext if x not in S):
                born.add(S)
    lost = set()
    for S, x in product(born, E):
        T = S-{x}
        # Any extension uses an r-edge meeting E-x in at least r-1 vertices.
        if not any(good(T | {z}) for z in candidates-T):
            lost.add(T)
    return len(born), len(lost)


def verify(name, host, probes, r, k, switches, snapshots, padded=False):
    H, keys, marks, base = host
    V = set().union(*H)
    assert all(len(e) == r for e in H)
    L = [keys[i] for i in switches]
    assert len(set(L)) == len(L)
    tr = list((triangles if name == 'HT' else simplices)(H))
    assert len(tr) == len(set(map(frozenset, tr)))
    if name == 'HT':
        # Even with the intersection test active, the simplex inventory
        # cannot acquire a witness through the inserted key.
        assert not any(t & set(L) for t in simplices(H))
    prev = None
    for mask, yes in snapshots:
        absent = {e for i, e in enumerate(L) if not (mask >> i & 1)}
        edges = H-absent
        for e in set(L)-absent:
            assert local_delta(edges, e) == (2 if name == 'simplex' else 1, 0)
        if name == 'core' or padded:
            cores = labels(V, edges)
        levels = labels(edges, (f for f in tr if not f & absent))
        if padded:
            assert len(set(cores.values())) == 1
            if name == 'HT':
                assert set(cores.values()) == {r}
        if name == 'core':
            assert (cores[marks[probes]] >= k) == yes
            assert min(cores[e] for e in base) >= k-1
            if not yes:
                assert max(cores[e] for e in base) == k-1
            # No newly completed triangle of either kind can touch a key.
            assert not any(t & set(L) for t in tr)
            assert not any(t & set(L) for t in triangles(H))
        else:
            assert (levels[marks[probes]] >= k) == yes
            assert min(levels[e] for e in base-absent) >= k-1
            if not yes:
                assert max(levels[e] for e in base-absent) == k-1
        current = cores if name == 'core' else levels
        if not yes:
            if prev is not None:
                assert all(prev[x] == current[x] for x in prev.keys() & current.keys())
            prev = current
        elif prev is not None:
            assert prev[marks[probes]] < current[marks[probes]]
    return len(snapshots)


def run(name, r, k, asks, switches, probe, states, padded=False):
    if name == 'core':
        host = core(asks, r, k, switches)
    elif name == 'HT':
        host = intersection(asks, r, k, switches, padded)
    else:
        host = simplex(asks, r, k, padded)
    return verify(name, host, probe, r, k, switches, states, padded)


def feedback(name, r, k, bits):
    yes = (bits[0] or bits[1]) or (bits[2] and bits[3])
    asks = [[[7]]] + [[[0]] if b else [[]] for b in bits] + [[[1, 2]], [[3], [4]], [[5, 6]]]
    return run(name, r, k, asks, [0], 7, [(0, False), (1, yes)])


def online(name, n, matrix):
    size, arcs, switches = wiring(n, matrix)
    asks = [[[]] for _ in range(size)]
    for i, (x, y) in enumerate(sorted(arcs)+switches):
        asks[x][0].append(size+i)
        asks.append([[y]])
    toggles = list(range(len(asks)-len(switches), len(asks)))
    states = [(m, bool(m >> (2*n)) and any(m >> i & 1 and m >> (n+j) & 1 for i, j in matrix))
              for m in range(1 << (2*n+1))]
    return run(name, 3, 2, asks, toggles, 0, states)


def exhaustive():
    # Compare both witness enumerators to direct enumeration. For every
    # insertion in rank three, verify the D=1 rigidity conclusion.
    U = frozenset(range(5))
    rows = list(complete(U, 3))
    cache = {}
    count = 0
    for mask in range(1 << len(rows)):
        H = {e for i, e in enumerate(rows) if mask >> i & 1}
        tri = {frozenset((a, b, c)) for a, b, c in combinations(H, 3)
               if a & b and a & c and b & c and not a & b & c}
        assert tri == set(map(frozenset, triangles(H)))
        sim = {frozenset(complete(U-{x}, 3)) for x in U if complete(U-{x}, 3) <= H}
        assert sim == set(map(frozenset, simplices(H)))
        top = {S for k in range(2, 6) for S in map(frozenset, combinations(U, k))
               if complete(S, 3) <= H and all(not complete(S | {x}, 3) <= H for x in U-S)}
        levels = labels(H, sim)
        for i, e in enumerate(rows):
            if e not in H:
                continue
            before, old = cache[mask ^ (1 << i)]
            delta = len(top-before), len(before-top)
            assert local_delta(H, e) == delta
            assert {f for f in before-top if len(f) == 3} == {
                f for f in old if not old[f] and levels[f]}
            if delta == (1, 0):
                assert all(levels[f] == old[f] for f in old)
            count += 1
        cache[mask] = top, levels
    return count


def main():
    print('Exhaustive edits:', exhaustive(), flush=True)
    for name in ['core', 'HT', 'simplex']:
        count = sum(feedback(name, 3, 2, b) for b in product([False, True], repeat=4))
        print(name, count, 'feedback snapshots', flush=True)
        count = 0
        for r, k in [(4, 2), (3, 3), (4, 3), (3, 4)]:
            count += run(name, r, k, [[[1]], [[0]]], [0], 1, [(0, False), (1, True)])
        if name != 'core':
            count += run(name, 3, 2, [[[0]]], [0], 0, [(0, False), (1, True)], True)
        print(name, count, 'higher rank / threshold / blanket snapshots', flush=True)
        count = sum(online(name, 1, mat) for mat in (set(), {(0, 0)}))
        if name == 'core':
            count += sum(online(name, 2, {p for i, p in enumerate(product(range(2), repeat=2))
                                          if mask >> i & 1}) for mask in range(16))
        print(name, count, 'online snapshots', flush=True)
    print('PASS.')


if __name__ == '__main__':
    main()
