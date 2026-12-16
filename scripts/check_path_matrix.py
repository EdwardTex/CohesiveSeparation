"""Check a single butterfly path matrix against independent physical readouts."""
from itertools import combinations, count, permutations, product

from check_bipartite import core, delta
from check_caps import labels, triangle_motifs
from check_clones import adj, mirror, undirected
from check_frozen_order import count_maximal
from check_link_index import column_host
from check_time_events import wiring
from check_twin_stream import core_switches, host


def network(depth):
    width = 1 << depth
    arcs = [(k, x, y) for k in range(depth) for x in range(width)
            for y in (x, x ^ (1 << k))]
    rows = {e: i for i, e in enumerate(arcs)}
    paths = []
    for s, t in product(range(width), repeat=2):
        x, mask = s, 0
        for k in range(depth):
            y = x ^ ((x ^ t) & (1 << k))
            mask |= 1 << rows[k, x, y]
            x = y
        assert x == t and mask.bit_count() == depth
        paths.append(mask)
    return arcs, paths


def reachability():
    arcs, paths = network(2)
    for missing in range(1 << len(arcs)):
        reach = [1 << s for s in range(4)]
        for layer in range(2):
            out = [0]*4
            for i, (k, x, y) in enumerate(arcs):
                if k == layer and not missing >> i & 1:
                    out[y] |= reach[x]
            reach = out
        for j, mask in enumerate(paths):
            s, t = divmod(j, 4)
            assert bool(reach[t] >> s & 1) == (missing & mask == 0)
    return (1 << len(arcs))*len(paths)


def rectangles(n, matrix, q, missing):
    # Two other peers per updated row. Fill only arcs present in the subgraph.
    ids = count()
    common = list(range(q))
    E = set()
    queries = []
    for i in range(n):
        rows = [next(ids) for _ in range(3)]
        E.update(product(rows, common + [q+j for a, j in matrix if a == i]))
        if missing >> i & 1:
            E.remove((rows[0], 0))
    for j in range(n):
        group = [next(ids) for _ in range(3)]
        E.update(product(group, common + [q+j]))
        e = group[0], q+j
        E.remove(e)
        queries.append(e)
        for k in range(1, q):
            E.update(product([next(ids)], common[:k]+[q+j]))
    return E, queries


def births(n, matrix, paths):
    cases = 0
    for q in (1, 2, 4):
        base, h, groups, _ = column_host(n, matrix, q, seal=False)
        for missing in (0, 1, 0x1234, 0xA524, 0xFFFF):
            E = base | {(h, groups[i][1]) for i in range(n) if missing >> i & 1}
            R, queries = rectangles(n, matrix, q, missing)
            for j, mask in enumerate(paths):
                r, x = groups[n+j]
                E.add((h, x))
                N = adj(mirror(E))
                assert N[r] == N[x]
                a = (mask & missing).bit_count()
                assert count_maximal(N, N[x] & N[h], set()) == q-1 + 2**a
                R.add(queries[j])
                assert (delta(R, queries[j])[0] > q) == (a > 0)
                cases += 1
    return cases


def peeling(n, matrix, paths):
    size, arcs, switches = wiring(n, matrix)
    asks = [[[]] for _ in range(size)]
    for a, b in sorted(arcs)+switches:
        asks[a][0].append(len(asks))
        asks.append([[b]])
    cases = 0
    for designated in (False, True):
        graph, edits, vertex = core_switches(
            asks, range(len(asks)-len(switches), len(asks)), 3, designated)
        assert len(edits) == 2*n+1
        # Keep the final return switch on, including in the initial state.
        initial = set.union(*core(graph-set(edits[:-1]), 3, 3))
        base, steps, edge, *_ = host(2, matrix, designated)
        spokes = [e for _, e in steps]
        initial_edges = undirected(base)
        for missing in (0, 1, 0x1234, 0xA524, 0xFFFF):
            active = {i for i in range(n) if missing >> i & 1}
            for j, path in enumerate(paths):
                trial = active | {n+j}
                G = graph - {e for i, e in enumerate(edits[:-1]) if i not in trial}
                alive = set.union(*core(G, 3, 3))
                F = undirected(base | {spokes[i] for i in trial})
                level = labels(F, triangle_motifs(F))
                hit = bool(missing & path)
                assert (vertex in alive if designated else bool(alive-initial)) == hit
                assert (level[tuple(sorted(edge))] >= 2 if designated else
                        any(level[e] >= 2 for e in initial_edges)) == hit
                if not hit:
                    active = trial
                cases += 1
    return cases


def fixed_point(domain, good):
    live = set(domain)
    while True:
        keep = {x for x in live if good(x, live)}
        if keep == live:
            return live
        live = keep


def induced(records, b):
    return fixed_point(set().union(*records),
                       lambda x, S: sum(x in e and e <= S for e in records) >= b)


def transferred_cores():
    # The degree-three demands of a bipartite graph are all that remains
    # after supplying the other directions, signs, parts or anchor points.
    left, right = set(range(3)), set(range(3, 6))
    domain = left | right
    pairs = list(product(left, right))
    A, C, F = (set(range(i, i+4)) for i in (6, 10, 14))
    for mask in range(1 << len(pairs)):
        E = {e for i, e in enumerate(pairs) if mask >> i & 1}
        target = set.union(*core(E, 3, 3))
        events = fixed_point(E, lambda e, S: all(sum(x in f for f in S) >= 3 for x in e))
        assert events == {e for e in E if set(e) <= target}
        arcs = E | set(permutations(A, 2)) | set(product(A, left)) | set(product(right, A))
        out, rev = adj(arcs), adj({(y, x) for x, y in arcs})
        assert fixed_point(domain | A, lambda x, S: min(len(out[x]&S), len(rev[x]&S)) >= 3) == target | A
        pos = adj(mirror(E | set(combinations(A, 2)) | set(combinations(C, 2))))
        neg = adj(mirror(set(product(domain | C, A))))
        assert fixed_point(domain | A | C, lambda x, S:
                           len(pos[x]&S) >= 3 and len(neg[x]&S) >= 2) == target | A | C
        parts = (left | A, right | C, F)
        J = adj(mirror(E | set(product(A, C)) | set(product(domain | A | C, F))))
        assert fixed_point(domain | A | C | F, lambda x, S: all(
            x in P or len(J[x]&P&S) >= b for P, b in zip(parts, (3, 3, 2)))) == target | A | C | F
        for p in (3, 4):
            pool = set(range(6, 9+p))
            records = [set(e) for e in combinations(pool, p)]
            records.extend(set(e) | set(range(6, 4+p)) for e in E)
            assert induced(records, 3) == target | pool
    return 1 << len(pairs)


def hyper_peers():
    cases = 0
    for p in (3, 4):
        external = range(5)
        links = list(combinations(external, p-1))
        for b, more in product((2, 3), (False, True)):
            group = range(5, 5+b+more)
            for mask in range(1, 1 << len(links)):
                star = [set(e) for i, e in enumerate(links) if mask >> i & 1]
                records = [e | {x} for e in star for x in group]
                records.extend(set(e) for e in combinations(external, p) if sum(e) % 2)
                edit = records.pop(0)
                old, new = induced(records, b), induced(records + [edit], b)
                assert bool(new-old) == (len(star) >= b and not edit <= old)
                if more:
                    assert new-old <= {5}
                    assert (5 in new) == (len(star) >= b)
                cases += 1
    return cases



if __name__ == '__main__':
    print('PASS', transferred_cores(), 'typed core transfers')
    print('PASS', hyper_peers(), 'uniform induced-degree peer checks')
    print('PASS', reachability(), 'source-sink answers by layered propagation')
    arcs, paths = network(2)
    n = len(arcs)
    assert n == len(paths)
    matrix = {(i, j) for i in range(n) for j, path in enumerate(paths) if path >> i & 1}
    print('PASS', births(n, matrix, paths), 'clique and closed-rectangle probes')
    print('PASS', peeling(n, matrix, paths), 'Core and Truss probes after negative prefixes')
