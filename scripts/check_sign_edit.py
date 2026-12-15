"""Physical signed and oriented graphs for sign/arc change reductions."""
from collections import defaultdict, deque
from itertools import combinations, product

from check_caps import labels, triangle_motifs
from check_net_delta import maxima
from check_time_events import pair, temporal_truss, tiles, wiring
from net_delta import joint


def truss(data):
    flags = {frozenset(t) for t in triangle_motifs(data)
             if sum(data[e] for e in t) % 2 == 0}
    return labels(data, flags), flags


def core(vertices, data, a, b):
    adj = defaultdict(set)
    for (x, y), s in data.items():
        adj[x, s].add(y)
        adj[y, s].add(x)
    def bad(i):
        return len(adj[i, 0]) < a or len(adj[i, 1]) < b
    live = set(vertices)
    todo = deque(i for i in live if bad(i))
    while todo:
        x = todo.popleft()
        if x in live:
            live.remove(x)
            for bit in range(2):
                for z in adj[x, bit]:
                    adj[z, bit].remove(x)
                    if bad(z):
                        todo.append(z)
    return live


def protect(data, n, k):
    # A private signed regular bipartite block per original vertex.
    fresh = max(map(max, data))+1
    result = data.copy()
    for x in range(n):
        L = [x] + list(range(fresh, fresh+2*k-1))
        R = range(fresh+2*k-1, fresh+4*k-1)
        fresh += 4*k-1
        for i, a in enumerate(L):
            for j, b in enumerate(R):
                result[a, b] = int((i+j) % (2*k) < k)
    return range(fresh), result


def flips():
    n = 5
    V = frozenset(range(n))
    E = list(combinations(sorted(V), 2))
    hits = 0
    # Gauge-fix all edges incident to x except the key as positive.
    for data in product(*[[None, 0] if a == 0 else [None, 0, 1] for a, b in E[1:]]):
        A = {e: s for e, s in zip(E, (0, *data)) if s is not None}
        B = dict(A)
        B[0, 1] = 1
        D = len(maxima(V, 'signed', A) ^ maxima(V, 'signed', B))
        if D > 2:
            continue
        hits += 1
        levels = []
        for G in [A, B]:
            t, flags = truss(G)
            assert t.pop((0, 1)) == sum((0, 1) in f for f in flags)
            levels.append(t)
        assert levels[0] == levels[1]
    return hits


def formula(r, clauses, padded=False):
    end = 3+2*r
    start = end+len(clauses)
    n = start+2*r
    edges = set(combinations(range(start), 2)) - {(0, 2)}
    edges -= {(i, i+1) for i in range(3, end, 2)}
    for j, c in enumerate(clauses, end):
        edges.remove((1, j))
        edges -= {(3+i, j) for i in c}
    edges.update(combinations([0, 1, *range(start, n)], 2))
    solutions = []
    for bits in product([0, 1], repeat=r):
        literals = {2*i+v for i, v in enumerate(bits)}
        if all(c & literals for c in clauses):
            solutions.append(frozenset({0} | {3+i for i in literals}))
    order = [1, *range(3, end), 0, 2, *range(end, n)]
    directed = {(a, b) for a, b in combinations(order, 2) if pair(a, b) in edges}
    old = directed-{(1, 0)} | {(0, 1)}
    changes = list(joint(range(n), 'ordered', old, directed))
    assert {s for t, s in changes if t == '-'} == set(solutions)
    A = {e: int(e == (0, 1) or (e[0] == 1 and e[1] >= start)) for e in edges}
    B = A.copy()
    B[0, 1] = 0
    D = list(joint(range(n), 'signed', A, B))
    assert {s for t, s in D if t == '-'} == set(solutions) | {frozenset([0, 1, *range(start, n)])}
    if not padded:
        return
    assert r >= 2  # Each SAT face must have at least three base vertices.
    for i, (x, y) in enumerate(sorted(edges-{(0, 1)})):
        private = range(n+i*n, n+(i+1)*n)
        for a, b in combinations([x, y, *private], 2):
            A[a, b] = B[a, b] = int(a == x and A[x, y])
    profiles = []
    for G in (A, B):
        V, H = protect(G, max(map(max, G))+1, n+1)
        # An external blocker for a changed base solution would have
        # to see all its vertices. No new common neighbor of the key
        # is allowed either.
        near = defaultdict(set)
        for x, y in H:
            if x < n <= y:
                near[x].add(y)
        assert not near[0] & near[1]
        for _, S in D:
            assert len(S) >= 3 and not set.intersection(*(near[x] for x in S))
        levels, _ = truss(H)
        assert levels[0, 1] == 2*r
        assert all(levels[e] == n for e in G if e != (0, 1))
        assert core(V, H, n+1, n+1) == set(V)
        assert not core(V, H, n+2, 0) and not core(V, H, 0, n+2)
        profiles.append(levels)
    assert profiles[0] == profiles[1]


def switches(events, keys):
    G = dict.fromkeys(events, 0)
    m = max(map(max, events))+1
    for a, b in keys:
        # Negative key balances one dummy triangle. Its sides stay at
        # level one when the key becomes positive.
        for x, z, bit in ((a, m+1, 1), (b, m+2, 0)):
            G[x, m] = G[x, z] = bit
            G[m, z] = 0
        m += 3
    return G


def online(n, matrix):
    E, L, probe, _ = temporal_truss(*wiring(n, matrix))
    data = switches(E, L)
    states = {}
    for mask in range(1 << len(L)):
        G = dict(data)
        G.update({e: int(not (mask >> i & 1)) for i, e in enumerate(L)})
        lev, flags = truss(G)
        positive = bool(mask >> (2*n)) and any(mask >> i & 1 and mask >> (n+j) & 1
                                               for i, j in matrix)
        assert (lev[probe] == 2) == positive
        assert all(lev[e] >= 1 for e in E)
        if not positive:
            assert max(lev.values()) == 1
        for i in range(len(L)):
            if mask >> i & 1:
                before = states[mask ^ (1 << i)]
                assert len(flags-before) == 2 and len(before-flags) == 1
        states[mask] = flags
    return len(states)


def circuit(bits):
    asks = [[[7]]] + [[[0]] if b else [[]] for b in bits] + [[[1, 2]], [[3], [4]], [[5, 6]]]
    yes = (bits[0] or bits[1]) or (bits[2] and bits[3])
    E, L, P, _ = tiles(asks)
    G = switches(E, L[:1])
    B, new = truss(G)
    G[L[0]] = 1
    A, old = truss(G)
    assert len(new-old) == 2 and len(old-new) == 1
    assert set(A.values()) == {1}
    assert (A != B) == (B[P[-1]] == 2) == yes


def main():
    print('D <= 2 cases:', flips(), flush=True)
    clauses = list(map(set, ((), (0,), (1,), (2,), (3,), (0, 3), (0, 1))))
    for p in product(clauses, repeat=2):
        formula(2, p)
    formula(2, [{0}], padded=True)
    formula(2, [set()], padded=True)
    for b in product([False, True], repeat=4):
        circuit(b)
    print('PASS. 51 formulas and 16 circuits.', flush=True)
    total = sum(online(1, G) for G in (set(), {(0, 0)}))
    total += sum(online(2, G) for G in (set(), {(0, 0), (1, 1)}, set(product(range(2), repeat=2))))
    print('PASS.', total, 'online snapshots.', flush=True)
    # The regular padding introduces no triangles. Test on a small tile.
    E, L, P, _ = tiles([[[]]])
    G = switches(E, L)
    V, H = protect(G, max(map(max, G))+1, 8)
    for bit in (0, 1):
        H[L[0]] = bit
        assert core(V, H, 8, 8) == set(V)
        assert not core(V, H, 9, 0) and not core(V, H, 0, 9)
    print('PASS. Signed regular protection.')


if __name__ == '__main__':
    main()
