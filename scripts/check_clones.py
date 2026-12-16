"""Peel physical graphs without consulting a twin or projection certificate."""
from collections import defaultdict
from itertools import combinations, product, count
from random import Random

from bipartite_gates import incidence
from check_bipartite import core
from check_caps import butterflies, labels, triangle_motifs


def vertices(edges):
    return {v for e in edges for v in e}


def undirected(edges):
    return {tuple(sorted(e)) for e in edges}


def adj(edges):
    out = defaultdict(set)
    for a, b in edges:
        out[a].add(b)
    return out


def mirror(edges):
    return edges | {(b, a) for a, b in edges}


def directed(arcs, c, f):
    out = adj(arcs)
    rev = adj({(b, a) for a, b in arcs})
    todo = set(arcs)
    while todo:
        a, b = todo.pop()
        if b not in out[a]:
            continue
        cycle = out[b] & rev[a]
        flow = (out[a] & out[b]) | (rev[a] & rev[b]) | (out[a] & rev[b])
        if len(cycle) >= c and len(flow) >= f:
            continue
        out[a].remove(b)
        rev[b].remove(a)
        for v in flow | cycle:
            todo.update(((a, v), (v, a), (b, v), (v, b)))
    return {(a, b) for a in out for b in out[a]}


def circuit(bits, k):
    # Feedback from the output disables even true input gates before activation.
    asks = [[[4]] if v else [[]] for v in bits] + [[[0, 1]], [[2], [3], [5]], [[4]]]
    cells, [(a, z)], marks, logic = incidence(asks, [5], k, k)
    u, = {r for r, c in cells if c == z and r in logic}
    permanent = {r for r, _ in cells} - logic
    cols = adj({(c, r) for r, c in cells})
    permanent |= {c for c, rows in cols.items() if len(rows) >= k and rows <= permanent}
    yes = (bits[0] or bits[1]) and bits[2]
    assert set.union(*core({e for e in cells if e[1] != z}, k, k)) == permanent
    active = set.union(*core(cells, k, k))
    assert (marks[4] in active) == (z in active) == (active != permanent) == yes
    return cells, logic, permanent, a, z, u, marks[4], yes, active


def pivots(data, k):
    cells, logic, fixed, a, z, u, target, yes, _ = data
    # Raw global problem. The last neighbor a has k-1 reliable supports
    # before insertion. Its final support encodes the circuit.
    hubs = range(-k, 0)
    rows = sorted({r for r, _ in cells if r in fixed and r != a})[:k]
    H = {(r, c) for r, c in cells if r != a or c == z}
    H.update(product([a, *rows], hubs))
    # Retain a's old private rectangle by substituting another permanent row.
    H.update((-k-3, c) for r, c in cells if r == a and c != z)
    low = set.union(*core(H - {(a, -1)}, k, k))
    high = set.union(*core(H, k, k))
    assert (a in low) == yes and bool(high-low) != yes
    for size in (k-1, k):
        hubs = range(-size, 0)
        t, s = -k-1, -k-2
        # One devoted row s forces all hubs even in the presence of feedback.
        if size == k-1:
            cols = adj({(c, r) for r, c in cells})
            pad = {c for c, rows in cols.items() if len(rows) == k and rows & logic == {u}}
            assert len(pad) == k-1  # includes z
            edges = {(r, c) for r, c in cells if c not in pad}
            edges.add((s, next(c for _, c in cells if c in fixed)))
            special = u
        else:
            edges = cells - {(a, z)} | {(t, z)}
            special = t
        stable_rows = {r for r, c in cells if c == z} - {u, a}
        edges.update(product([s, special, *stable_rows], hubs))
        pre = edges - {(s, -1)}
        low = set.union(*core(pre, k, k))
        high = set.union(*core(edges, k, k))
        assert low == fixed and (target in high) == yes
        assert labels(vertices(pre), map(set, pre)) == {
            i: k if i in fixed else k-1 for i in vertices(pre)}
        assert bool(high-low) == (size == k or yes)


def cones(data, k):
    cells, _, fixed, _, z, _, target, yes, active = data
    for size in (k, k+1):
        hubs = range(-size, 0)
        edit = (-1, z)
        G = undirected(cells) | set(product(hubs, vertices(cells)))
        pre = G - {edit}
        old_tri = set(tuple(sorted(t)) for t in triangle_motifs(pre))
        new_tri = set(tuple(sorted(t)) for t in triangle_motifs(G))
        assert len(new_tri-old_tri) == k
        assert {e for t in old_tri for e in t} == pre  # no old maximal edge
        low, high = [{e for e, j in labels(H, triangle_motifs(H)).items() if j >= k}
                     for H in (pre, G)]
        def induced(S):
            return undirected({e for e in cells if set(e) <= S}) | set(product(hubs, S))
        assert high == induced(active)
        expect = induced(fixed) if size == k else (induced(active) - set(product([-1], active-fixed)))
        assert low == expect
        assert ((-1, target) in high-low) == bool(high-low-{edit}) == yes
        A = mirror(G)
        before = directed(A - {edit}, k, k)
        after = directed(A, k, k)
        assert after == mirror(high)
        if size == k:
            assert before == mirror(low)
            # The second threshold axis leaks the post-edit answer.
            assert directed(A - {edit}, 0, k) == mirror(high) - {edit}
        # Choose hubs -> columns -> rows -> hubs as the forward rotation.
        assert ((target, -1) in after-before) == bool(after-before-{edit}) == yes


def maximal(edges, V):
    N = adj(mirror(edges))
    def visit(S, rest, passed):
        if not rest and not passed:
            yield S
        while rest:
            v = rest.pop()
            yield from visit(S | {v}, rest & N[v], passed & N[v])
            passed.add(v)
    return set(visit(frozenset(), set(V), set()))


def seal(n, F):
    s = n+1
    ids = count(n)
    def part(first=()):
        return [*first, *(next(ids) for _ in range(s-len(first)))]
    X, Z = part(), part()
    edit = X[0], Z[0]
    G = set(product(X, Z))
    # Five equal parts per block. No private point sees both X and Z.
    blocks = [([u], [v]) for u, v in F] + [(A, [v]) for A in (X, Z) for v in range(n)]
    for A, B in blocks:
        for L, R in combinations([part(A), part(B), part(), part(), part()], 2):
            G.update(undirected(product(L, R)))
    V = vertices(G)
    old = G - {edit}
    for H in [old, G]:
        assert set(labels(V, map(set, H)).values()) == {4*s}
        level = labels(H, triangle_motifs(H))
        assert all(j == (n if a in X and b in Z else 3*s) for (a, b), j in level.items())
    low = maximal(old, V)
    high = maximal(G, V)
    assert low <= high and high-low == {m | set(edit) for m in maximal(F, range(n))}


def sharp(k):
    for size in (k+1, k+2):
        G = set(product(range(size), (size, size+1)))
        old = G-{(0, size)}
        low, high = [{e for e, j in labels(H, butterflies(H)).items() if j >= k}
                     for H in (old, G)]
        assert high == G and (not low if size == k+1 else low == {e for e in old if e[0] != 0})



def temporal(records, k, truss):
    events = set(records)
    while True:
        keep = set()
        for e in events:
            a, b, t = e
            near = [q for q in events if abs(q[2]-t) <= 1]
            if truss:
                ext = sum(1 for p, q in combinations(near, 2)
                          if len({p[:2], q[:2], e[:2]}) == 3 and
                          len(vertices((p[:2], q[:2], e[:2]))) == 3 and abs(p[2]-q[2]) <= 1)
                ok = ext >= k
            else:
                ok = all(sum(u in q[:2] for q in near) >= k for u in (a, b))
            if ok:
                keep.add(e)
        if keep == events:
            return keep
        events = keep



def intersection_threshold(k, rank, size):
    from check_uniform import triangles
    ids = count(size)
    def edge(i, a, b):
        return frozenset([i, a, b, *(next(ids) for _ in range(rank-3))])
    # Extra points are private to a role, shared across copies of the role
    # so the physical incident hyperedge remainders agree.
    templates = [edge(0, a, b)-{0} for a, b in [(-1, -2), (-1, -3), (-2, -4)]]
    G = {T | {i} for T in templates for i in range(size)}
    edit = templates[0] | {0}
    T = list(triangles(G))
    assert len(T) == size*(size-1)
    assert set(labels(G, T).values()) == {size-1}
    old = G-{edit}
    low = {e for e, j in labels(old, triangles(old)).items() if j >= k}
    clean = {e for e in old if 0 not in e}
    assert (clean <= low) == (size >= k+2)


def multipartite_threshold(k, p):
    from check_uniform import simplices
    parts = [range(i*k, (i+1)*k) for i in range(p+1)]
    G = {frozenset(t) for blocks in combinations(parts, p) for t in product(*blocks)}
    edit = frozenset(block[0] for block in parts[:-1])
    target = (edit-{0}) | {p*k}
    assert labels(G, simplices(G))[target] == k
    old = G-{edit}
    assert labels(old, simplices(old))[target] < k
    # Induced hyperedge degree uses disjoint blocks of p-1 nonclone points.
    blocks = [range(k+i*(p-1), k+(i+1)*(p-1)) for i in range(k)]
    H = {frozenset([j, *b]) for j in range(k) for b in blocks}
    before = H-{frozenset([0, *blocks[0]])}
    assert labels(vertices(H), H)[k] == k and labels(vertices(H), before)[k] < k


def histories():
    # Switch x between two unrelated sets of twins, changing many records at once.
    from check_uniform import triangles
    rng = Random(6891)
    left, right, rest = [-6, -5, -4], [-3, -2, -1], list(range(5))
    x = -7
    tests = 0
    for model in ('event-core', 'event-truss', 'directed', 'intersection'):
        changes = set()
        for _ in range(32):
            if model.startswith('event'):
                common = {(a, b, t) for a, b in combinations(rest, 2) for t in range(3)
                          if rng.random() < 0.55}
                star = {(v, b, t) for side in (left, right) for b in rest for t in range(3)
                        if rng.random() < 0.48 for v in side}
                solve = lambda G: temporal(G, 2, model == 'event-truss')
            elif model == 'directed':
                common = {(a, b) for a in rest for b in rest if a != b and rng.random() < 0.7}
                star = {(b, v) if rev else (v, b) for side in (left, right) for b in rest
                        for rev in (True, False) if rng.random() < 0.77 for v in side}
                solve = lambda G: directed(G, 1, 2)
            else:
                common = {frozenset(e) for e in combinations(rest, 3) if rng.random() < 0.3}
                star = {frozenset((v, a, b)) for side in (left, right)
                        for a, b in combinations(rest, 2) if rng.random() < 0.28 for v in side}
                solve = lambda G: {e for e, j in labels(G, triangles(G)).items() if j >= 2}
            def copy(S, y):
                return {type(e)(x if i == y else i for i in e) for e in S if y in e}
            fixed = common | star
            old, new = (solve(fixed | copy(fixed, y)) for y in (left[0], right[0]))
            assert new == {e for e in old if x not in e} | copy(old, right[0])
            assert solve(fixed) == {e for e in new if x not in e}
            changes.add((bool(old-new), bool(new-old)))
            tests += 1
        assert (True, True) in changes
    print("PASS.", tests, "mixed star edits with different pre/post twins and fresh peeling.")


if __name__ == '__main__':
    histories()
    for k in (3, 4):
        for bits in product((False, True), repeat=3):
            data = circuit(bits, k)
            pivots(data, k)
            cones(data, k)
    print("PASS. 48 Core, 32 Truss and 32 two-demand D-Truss updates, including promised old tables.")
    for k in range(1, 7):
        sharp(k)
        for rank in (3, 4, 5):
            for size in (k+1, k+2):
                intersection_threshold(k, rank, size)
    for k in (2, 3, 4):
        for rank in (2, 3, 4):
            multipartite_threshold(k, rank)
    print("PASS. 36 intersection and 18 simplex or induced-degree updates at the copy bounds.")
    for n in (1, 2, 3):
        pairs = list(combinations(range(n), 2))
        for subset in product((False, True), repeat=len(pairs)):
            seal(n, {e for e, use in zip(pairs, subset) if use})
    print("PASS. 12 butterfly updates and 11 full-label hosts with complete maximal families.")
