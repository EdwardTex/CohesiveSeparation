"""Rebuild the old decomposition before using the circuit output."""
from itertools import combinations, permutations, product, count
from random import Random

from bipartite_gates import ladder
from check_bipartite import delta
from check_caps import labels, butterflies, triangle_motifs
from check_clones import adj, circuit, directed, mirror, undirected, vertices


def wings(k, bits, mode):
    local = {}
    def switch(board, k):
        x, y, v, c, w, d = board.fresh(6)
        t = k-2 if mode == 'global' else k-1
        twins = board.fresh(t)
        board.block([x, *twins], [y, c, w, d])
        board.block(board.fresh(k), [c, w, d])
        board.block(board.fresh(k+1), [y, w])
        board.block([v], [y, c])
        if mode != 'designated':
            board.solid((v, c), k)
        local.update(P=(v, y), Q=(v, c), twins=twins, cells=set(board.cells))
        return (x, y), (v, y)
    # In raw mode this is a readout position. A true output may use
    # its own ladder square to keep the port before insertion.
    asks = [[[4]] if b else [[]] for b in bits] + [[[0, 1]], [[2], [3], [5]], [[4]]]
    G, [edit], marks, logic = ladder(asks, [5], k, make_switch=switch)
    x, y = edit
    N = adj(G)
    assert all(N[x] == N[r] for r in local['twins'])
    assert delta(G, edit)[0] == 4
    old = G-{edit}
    low, high = [labels(H, butterflies(H)) for H in (old, G)]
    P, Q = local['P'], local['Q']
    if mode != 'raw':
        # Constant-size board with the ladder removed. Only its port can
        # receive the extra square at level k-1.
        slab = local['cells']-{edit}
        pred = labels(slab, butterflies(slab))
        pred[P] = k-1
        if mode == 'designated':
            pred[Q] = k-1
        pred.update({e: k-1 if e in logic else k for e in old-slab})
        assert low == pred, [(e, pred[e], low[e]) for e in old if pred[e] != low[e]][:5]
    yes = (bits[0] or bits[1]) and bits[2]
    gain = {e for e in old if low[e] < k <= high[e]}
    assert (marks[4] in gain) == (yes and mode != 'raw')
    assert (P in gain) == bool(gain) == {'global': yes, 'designated': True, 'raw': not yes}[mode]


def raw_wings():
    # Zero to two extra rows of every possible kind on four columns.
    tests = 0
    for k in (2, 3, 4):
        for t in (k-1, k, k+1):
            for d in range(1, 5):
                for a, b in product(range(16), repeat=2):
                    G = set(product(range(t+1), range(d)))
                    G.update((t+1+i, j) for i, mask in enumerate((a,b)) for j in range(4)
                             if mask & (1 << j))
                    old = G-{(0, 0)}
                    low, high = [{e for e, h in labels(H, butterflies(H)).items() if h >= k}
                                 for H in (old,G)]
                    fly = [m for m in butterflies(G) if (0, 0) in m]
                    diff = high & old - low
                    assert bool(diff) == (len(fly) >= k and any(m & old - low for m in fly))
                    if t >= k:
                        pair = {i for i, c in old if c == 1 and (i, 0) in old}
                        expect = {(0, 1)} if d == 2 else set()
                        if d == 2 and len(pair) == k:
                            expect.update(product(pair, (0, 1)))
                        assert diff == expect
                    tests += 1
    print("PASS.", tests, "Bitruss snapshots at and around the two thresholds.")


def pivot_tables(data, k):
    H, _, fixed, _, z, _, _, _, _ = data
    def table(B):
        return labels(vertices(B), map(set, B))
    assert table(H-{e for e in H if e[1] == z}) == {
        v: k if v in fixed else k-1 for v in vertices(H)-{z}}
    hubs = range(-k, 0)
    G = undirected(H) | set(product(hubs, vertices(H)))
    old = G-{(-1, z)}
    assert labels(old, triangle_motifs(old)) == {
        e: k if set(e) <= fixed | set(hubs) else k-1 for e in old}


def intersection_motifs(H):
    from collections import defaultdict
    star = defaultdict(set)
    for e in H:
        for p in e:
            star[p].add(e)
    seen = set()
    for e in H:
        for a, b in combinations(sorted(e), 2):
            # f and g are interchangeable. Avoid scanning a hub for every incident record.
            if len(star[a]) > len(star[b]):
                a, b = b, a
            for f in star[a]:
                for c in f-e:
                    for g in star[b] & star[c]:
                        if not e & f & g:
                            triple = frozenset([e, f, g])
                            if triple not in seen:
                                yield triple
                                seen.add(triple)


def hyper(data, k, port):
    H, _, fixed, a, z, _, target, yes, _ = data
    ids = count(max(vertices(H))+1)
    hubs = range(-k-port, 0)
    v, b, d = next(ids), next(ids), next(ids)
    if port:
        H = H-{(a, z)} | {(v, z)}
    base = {frozenset((u, w, next(ids))) for u, w in H}
    tag = {u: next(ids) for u in vertices(H)}
    def spoke(i, u):
        return frozenset((i, u, tag[u]))
    extra = set()
    edit = spoke(-1, z)
    if port:
        for i in hubs:
            extra.add(frozenset((i, tag[v], b)))
            extra.add(frozenset((i, b, d)))
        edit = frozenset((-1, tag[v], b))
    G = base | extra | {spoke(i, u) for i in hubs for u in tag}
    old = G-{edit}
    M = list(intersection_motifs(G))
    assert len(M) == len(H)*len(hubs) + port*k*(k+1)
    low = labels(old, [m for m in M if edit not in m])
    high = labels(G, M)
    keep = {e for e in base if len(e & fixed) == 2} | {spoke(i,u) for u in fixed for i in hubs}
    assert low == {e: k if e in keep else k-1 for e in old}
    gain = {e for e in old if low[e] < k <= high[e]}
    assert (spoke(-1, target) in gain) == yes
    assert bool(gain) == (port or yes)


def mixed_intersections():
    rng = Random(3881)
    tests = promoted = 0
    for k in (2, 3):
        copies = list(range(-k-1, 0))
        for _ in range(170):
            roles = [set(p) for p in combinations(range(6), 2) if rng.randrange(5) == 0]
            if not roles:
                continue
            G = {frozenset(r | {i}) for r in roles for i in copies}
            G |= {frozenset(p) for p in combinations(range(6), 3) if rng.randrange(5) == 0}
            edit = frozenset(roles[0] | {-1})
            old = G-{edit}
            M = list(intersection_motifs(G))
            low = {e for e,j in labels(old,[m for m in M if edit not in m]).items() if j >= k}
            high = {e for e,j in labels(G,M).items() if j >= k}
            pins = {e for m in M if len(set().union(*m) & set(copies)) >= 2 for e in m}
            assert pins <= high
            clean = {e for e in G if -1 not in e}
            predicted = low | {(e-{-2}) | {-1} for e in low if -2 in e}
            diff = high & old - low
            assert bool(diff) == bool((pins & clean - low) | (predicted & old - low))
            if pins & clean <= low:
                assert high == predicted
            tests += 1
            promoted += bool(diff)
    print("PASS.", tests, "intersection tests with", promoted, "positive answers.")


def sinks(H, k, z, fixed, active, full_grid=False):
    # The orientation is hubs -> columns -> rows -> hubs.
    hubs = list(range(-k, 0))
    rows, cols = {r for r, _ in H}, {c for _, c in H}
    A = {(c,r) for r,c in H} | set(product(hubs, cols)) | set(product(rows, hubs))
    edit = (-1, z)
    ids = count(max(rows | cols)+1)
    targets = [next(ids) for _ in range(k)]
    blocks = []
    for group in [hubs]+[[u] for u in rows | cols]:
        P = [next(ids) for _ in range(k+2)]
        block = set(product(group, targets)) | set(permutations(P, 2))
        block |= mirror(set(product(P, group+targets)))
        blocks.append(block)
    Q = set().union(*blocks)
    assert Q.isdisjoint(A)
    G = Q | A
    old = G-{edit}
    # Across the whole grid each auxiliary block is one of two constant types.
    def inside(S):
        return {e for e in A if set(e) <= set(hubs) | S}
    grid = product(range(3*k+4), repeat=2) if full_grid else [(k-1,k), (k,k), (k,k+1), (k+1,0)]
    for c, f in grid:
        if max(c, f) <= k:
            expect = Q | (inside(fixed) if c == k else A-{edit})
        else:
            expect = set().union(*(directed(block, c, f) for block in blocks))
        assert directed(old, c, f) == expect, (c, f)
    assert directed(G, k, k) == Q | inside(active)


if __name__ == '__main__':
    raw_wings()
    for k in (2,3,4):
        for bits in product((False, True), repeat=3):
            for mode in ('global','designated','raw'):
                wings(k,bits,mode)
    print("PASS. 72 Bitruss circuits with four maximal births.")
    mixed_intersections()
    # Every threshold on small directed systems, including the boundary
    # of the range in which any private block can survive.
    for k in (2,3):
        H = set(product(range(k), range(k, 2*k)))
        sinks(H, k, k, set(), vertices(H), True)
    print("PASS. Full directed grids for two physical systems.")
    for bits in product((False, True), repeat=3):
        data = circuit(bits, 3)
        pivot_tables(data, 3)
        for port in (False, True):
            hyper(data, 3, port)
        if bits[:2] == (True, False):
            H, _, fixed, _, z, _, _, _, active = data
            sinks(H, 3, z, fixed, active)
    print("PASS. Eight Core and cone tables, 16 intersection circuits and two directed circuits.")
