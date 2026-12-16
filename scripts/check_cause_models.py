"""Seven physical transfers and the outer quantifiers in docs/CAUSES.md."""
from itertools import combinations, product, permutations
from math import comb, prod

from bipartite_gates import incidence, ladder
from causes import choices, edge, minimal
from check_bipartite import core
from check_caps import labels, butterflies, triangle_motifs
from check_clones import directed, vertices, mirror, undirected


def peel(domain, test):
    while True:
        new = {v for v in domain if test(domain, v)}
        if new == domain:
            return new
        domain = new


def core_variants(cells, q):
    rows, cols = map(set, zip(*cells))
    V = rows | cols
    H = mirror(cells)
    def adj(pairs):
        d = {v: set() for v in vertices(pairs)}
        for v, w in pairs:
            d[v].add(w)
        return d

    n = adj(H)
    ordinary = q in peel(V, lambda live, v: len(n[v] & live) >= 3)
    two = q in core(cells, 3, 3)[0]
    ts = peel(cells, lambda live, e: all(sum(v in f for f in live) >= 3 for v in e))
    events = any(q in e for e in ts)  # a ring endpoint has exactly three records
    triples = {frozenset([a, b, -1]) for a, b in cells}
    hyper = q in peel(V | {-1}, lambda live, v:
                      sum(v in f and f <= live for f in triples) >= 3)
    pad = set(range(-4, 0))
    arcs = cells | set(permutations(pad, 2)) | set(product(pad, rows)) | set(product(cols, pad))
    out, inc = adj(arcs), adj({(y, x) for x, y in arcs})
    digraph = q in peel(V | pad, lambda s, v: min(len(out[v] & s), len(inc[v] & s)) >= 3)
    part = [set(range(-3*i-3, -3*i)) for i in range(3)]
    links = H | mirror(set(product(V, part[2]))) | {
        (i, j) for a, b in permutations(part, 2) for i, j in product(a, b)}
    n = adj(links)
    groups = [part[0] | rows, part[1] | cols, part[2]]
    multi = q in peel(set.union(*groups), lambda s, v:
                      all(len(n[v] & s & g) >= 3 for g in groups if v not in g))
    a, b = pad, set(range(-8, -4))
    pos = adj(H | set(permutations(a, 2)) | set(permutations(b, 2)))
    neg = adj(mirror(set(product(V | b, a))))
    signed = q in peel(V | a | b, lambda s, v: len(s & pos[v]) >= 3 and bool(s & neg[v]))
    return ordinary, two, events, hyper, digraph, multi, signed


def truss_variants(cells, q, wing, port):
    rows, cols = map(set, zip(*cells))
    tip = {-3, -2, -1}
    arcs = cells | set(product(tip, rows)) | set(product(cols, tip))
    base = undirected(arcs)
    triangles = list(triangle_motifs(base))
    probe = (-1, q)
    plain = labels(base, triangles)[probe] >= 3
    # These three interpretations have the very same witness inventory.
    assert all(all(len(vertices(t) & part) == 1 for part in (rows, cols, tip)) for t in triangles)
    stamped = {e: (*e, 0) for e in base}
    events = labels(stamped.values(), [{stamped[e] for e in t} for t in triangles])[stamped[probe]] >= 3
    sign = dict.fromkeys(base, 1)
    signed = labels(base, [t for t in triangles if prod(sign[e] for e in t) == 1])[probe] >= 3
    multi = plain
    # Private padding preserves pair contacts and triple intersection exactly.
    lifted = {e: frozenset([*e, -4-i]) for i, e in enumerate(sorted(base))}
    # Group pairs of contact vertices by the unique record containing them.
    contact = {}
    neighbors = {}
    for record in lifted.values():
        for a, b in permutations(record, 2):
            assert (a, b) not in contact
            contact[a, b] = record
            neighbors.setdefault(a, set()).add(b)
    triples = []
    for (a, b), first in contact.items():
        if a < b:
            for c in neighbors[a] & neighbors[b]:
                if b < c:
                    triple = {first, contact[b, c], contact[c, a]}
                    if len(triple) == 3:
                        triples.append(triple)
    assert len(triples) == len(triangles)
    hyper = labels(lifted.values(), triples)[lifted[probe]] >= 3
    wing_bit = labels(wing, butterflies(wing))[port] >= 2
    sink = {-7, -8, -9}
    G = arcs | set(product(vertices(arcs), sink))
    for v in vertices(arcs):
        guard = set(range(100+max(rows | cols)+5*(v+3), 105+max(rows | cols)+5*(v+3)))
        G |= set(permutations(guard, 2)) | mirror(set(product(guard, sink | {v})))
    cycle = probe in directed(G, 3, 3)
    return plain, wing_bit, events, hyper, cycle, multi, signed


def graphs():
    # (first or second) and third
    asks = [[[1, 2], [3]], [], [], []]
    cells, switches, marks, _ = incidence(asks, [1, 2, 3], 3, 3)
    board, keys, ports, _ = ladder(asks, [1, 2, 3], 2)
    for bits in product([False, True], repeat=3):
        yes = (bits[0] or bits[1]) and bits[2]
        active = cells-{x for x, b in zip(switches, bits) if not b}
        wing = board-{x for x, b in zip(keys, bits) if not b}
        assert core_variants(active, marks[0]) == (yes,)*7
        assert truss_variants(active, marks[0], wing, ports[0]) == (yes,)*7
    print("PASS. Seven Core and seven Truss transfers on eight subsets.")


def cliques():
    # (v1 or v2) and (v3 or not v1), one mandatory marker per input.
    parts = choices(3, [[1, 2], [3, -1]]) + [[0]]*3
    V = [(i, j) for i, p in enumerate(parts) for j in range(len(p))]
    key = [((i, 0), (5+i, 0)) for i in range(3)]
    all_edges = {(a, b) for a, b in combinations(V, 2) if a[0] != b[0] and
                 (a[0] >= 5 or b[0] >= 5 or parts[a[0]][a[1]] != -parts[b[0]][b[1]])}
    k, n = len(parts), len(V)
    old = None
    for mask in range(8):
        absent = {e for i, e in enumerate(key) if not mask >> i & 1}
        es = all_edges-absent
        yes = bool(mask & 2 or (mask & 1 and mask & 4))
        assert any(set(combinations(p, 2)) <= es for p in combinations(V, k)) == yes
        # Left sentinels. Right vertices indexed by all possible graph edges.
        left = V + [(10, i) for i in range(3)]
        cells = {(v, e) for e in all_edges for v in left if v not in e and
                 (v[0] != 10 or key[v[1]] != e or e not in absent)}
        if mask == 0:
            old = cells
        assert len(cells-old) == mask.bit_count()
        assert any(sum(all((v, e) in cells for v in p) for e in all_edges) >= comb(k, 2)
                   for p in combinations(left, n-k+3)) == yes
        # Rank three. Each base part and the extra singleton must occur.
        extra = (11, 0)
        triples = {t for t in combinations(V+[extra], 3) if
                   len({u[0] for u in t}) == 3 and (t[-1] != extra or t[:2] in es)}
        assert any(set(combinations(p, 3)) <= triples
                   for p in combinations(V+[extra], k+1)) == yes
    print("PASS. Selector, rectangular and rank-three encodings.")


def outer():
    for a, b in product(range(8), repeat=2):
        for k in (1, 2, 3):
            guard = ((1 << k)-1) << 3
            v = [bool(s & b or (s & guard == guard and s & a)) for s in range(1 << (3+k))]
            assert any(s.bit_count() > k for s in minimal(v)) == bool(a & ~b)
    for bad in range(16):
        def qbf(s):
            if s & 3 == 3 or s & 12 == 12:
                return True
            if not s & 3 or not s & 12:
                return False
            a = int(bool(s & 2))+2*int(bool(s & 8))
            return bool(s & 16 or bad >> a & 1)
        assert any(s.bit_count() > 2 for s in minimal([qbf(s) for s in range(32)])) == (bad != 15)
    print("PASS. 192 parallel-oracle comparisons and 16 quantified tests.")


if __name__ == '__main__':
    graphs()
    cliques()
    outer()
