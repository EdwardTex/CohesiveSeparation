"""Check local demand tests against unpinned graph peeling and physical circuits."""
from itertools import combinations, product
from math import prod
from types import SimpleNamespace

from check_one_birth import Graph, cliques, layout, neighbors
from check_part_budget import Host, A, B, C, D
from check_parts import edge, peel, subsets


def local(colors, edges, r, t, rows=None):
    """Return the two fixed points, intermediate witnesses and deficits."""
    parts = set(range(2, len(t)))
    if rows is None:
        faces = {i: cliques(colors, edges, i) for i in range(r-2, r+2)}
    else:
        faces = {i: {frozenset(x) for f in rows for x in combinations(f, i)}
                 for i in range(r-2, r+2)}

    def inside(x, pool):
        return all(x-{v} in pool for v in x)

    def demand(pool, rank):
        rules = ((w-{v}, colors[v], [w-{u} for u in w if u != v])
                 for w in faces[rank+1] if inside(w, pool) for v in w)
        return peel(pool, lambda x: parts-{colors[v] for v in x}, rules, t)

    h = demand(faces[r-2], r-2)
    w = {x for x in faces[r-1] if inside(x, h)}
    q = demand({x for x in faces[r] if inside(x, w)}, r)
    short = {}
    for m in w:
        for i in parts-{colors[v] for v in m}:
            n = sum(m | {v} in q for v, j in enumerate(colors) if j == i)
            if n < t[i]:
                short[m, i] = n
    assert bool(h) == bool(w)
    return h, w, q, short


def facets(colors, edges):
    adj = neighbors(colors, edges)
    return {x for i in range(len(set(colors))+1) for x in cliques(colors, edges, i)
            if not any(x <= a for a in adj)}


def orientable(colors, edges, rows):
    """A tournament is transitive iff it contains no directed triangle."""
    if any(x < y for x in rows for y in rows):
        return False
    triples = cliques(colors, edges, 3)
    forbidden = {x for x in triples if not any(x <= f for f in rows)}
    # Each missing face inside a clique must contain a forbidden triple.
    for size in range(4, len(set(colors))+1):
        for x in cliques(colors, edges, size):
            if not any(x <= f for f in rows) and not any(z <= x for z in forbidden):
                return False
    if not forbidden:
        return True
    # Triangle constraints suffice. Unconstrained edges may be oriented arbitrarily.
    order = sorted({e for x in triples for e in combinations(sorted(x), 2)})
    tests = []
    for x in triples:
        a, b, c = sorted(x)
        tests.append((order.index((a, b)), order.index((b, c)), order.index((a, c)),
                      x in forbidden))
    return any(all((bits[i] == bits[j] != bits[k]) == cyclic for i, j, k, cyclic in tests)
               for bits in product((0, 1), repeat=len(order)))


def columns(b, need, weight):
    """Unlabelled same-color points, encoded by disjoint sets of facet rows."""
    def visit(j, blocks):
        if b-j < sum(max(weight-len(x), 0) for x in blocks)+weight*max(need-len(blocks), 0):
            return
        if j == b:
            yield blocks
            return
        yield from visit(j+1, blocks)  # omitted color
        for i, x in enumerate(blocks):
            yield from visit(j+1, blocks[:i]+(x | {j},)+blocks[i+1:])
        yield from visit(j+1, blocks+(frozenset({j}),))
    yield from visit(0, ())


def search(r, t, limit=None, directed=False):
    """Exact (beta, alpha, gamma) up to limit. No bound on points per color."""
    assert r >= 3 and len(t) >= r+2 and min(t) >= 1 and t[A] >= t[B]
    m = r-1
    parts = range(2, len(t))
    lower = prod(sorted(t[2:])[-m:])
    ceiling = 1+m*prod(t[2:])
    cap = ceiling if limit is None else min(limit, ceiling)
    answer = [None]*3
    for b in range(lower, cap+1):
        choices = []
        for i in parts:
            weight = prod(sorted(t[j] for j in parts if j != i)[1-m:])
            choices.append(list(columns(b, t[i], weight)))
        for cols in product(*choices):
            rows = [set() for _ in range(b)]
            colors = []
            for i, col in zip(parts, cols):
                for block in col:
                    for j in block:
                        rows[j].add(len(colors))
                    colors.append(i)
            if any(len(x) < m-1 for x in rows):
                continue
            rows = set(map(frozenset, rows))
            if len(rows) != b:
                continue
            edges = {edge(a, z) for x in rows for a, z in combinations(x, 2)}
            if directed:
                if not orientable(colors, edges, rows):
                    continue
            elif facets(colors, edges) != rows:
                continue
            h, w, _, short = local(colors, edges, r, t, rows)
            if len(set().union(*h)) != len(colors):
                continue
            missing = any(not any(x <= f and len(f) == len(parts) for f in rows) for x in w)
            hard = short if t[A] == 1 else missing if t[:2] == (2, 1) and max(t[2:]) == 1 else True
            for j, ok in enumerate((True, max(t) > 1 or missing, hard)):
                if ok and answer[j] is None:
                    answer[j] = b
            if all(answer):
                return tuple(answer)
    return tuple(answer)


def small_links():
    # Isolated padding vertices can be removed before counting births.
    colors = [C, C, D, D, 4, 4]
    all_edges = [e for e in combinations(range(6), 2) if colors[e[0]] != colors[e[1]]]
    profiles = [(1, 1)+u for u in product((1, 2), repeat=3)]
    minima = {t: [100]*3 for t in profiles}
    for edges in subsets(all_edges):
        z = {x for x in facets(colors, edges) if len(x) >= 2}
        active = set().union(*z)
        b = len(z)
        host = SimpleNamespace(r=3, p=5, colors=colors+[A, B])
        _, live = layout(host, edges | {(6, 7)} | set(product(range(6), [6, 7])))
        for t in profiles:
            h, w, q, short = local(colors, edges, 3, t)
            if not w:
                assert not live(t)
                continue
            # Compare a standalone certificate with unrestricted graph peeling.
            actual = live(t)
            arms = {m | {a} for m in w for a in (6, 7)}
            assert (arms <= actual) == (not short)
            if not short:
                assert actual == arms | q | {x | {6, 7} for x in h}
            lo, mid, hi = sorted(t[2:])
            bound = mid*hi
            assert b >= bound
            if b == bound:
                assert lo == 1
                assert all(sum(colors[v] == i for v in active) == t[i] for i in (2, 3, 4))
                assert all(edge(u, v) in edges for u, v in combinations(active, 2)
                           if colors[u] != colors[v])
            if lo > 1 or short:
                assert b >= bound+mid
            missing = any(not any(m <= f and len(f) == 3 for f in z) for m in w)
            for i, yes in enumerate((True, hi > 1 or missing, short)):
                if yes:
                    minima[t][i] = min(minima[t][i], b)
    assert minima[profiles[0]] == [1, 3, 3]
    print('K222 observed minima (None means not observed):',
          {t[2:]: [v if v < 100 else None for v in a] for t, a in minima.items()})


class Circuit(Graph):
    """Lift two feedback gates by a common clique. Switch meets logic in yM."""
    strip = Host.strip

    def signal(self, t, ends, reserved):
        f = self.anchor | set(ends)
        assert f not in self.signals
        self.signals.add(f)
        self.join(f)
        for i in set(range(self.p))-{self.colors[v] for v in f}:
            n = t[i]-reserved.count(i)
            assert n >= 0
            for _ in range(n):
                self.join(f | {self.point(i)})

    def __init__(self, colors, edges, m, t, bit, masks=False, rows=None):
        assert rows is None or not masks
        self.r, self.p = len(m)+1, len(t)
        self.colors, self.edges = list(colors), set(edges)
        self.signals = set()
        h, w, q, short = local(colors, edges, self.r, t, rows)
        assert m in w and D not in {colors[v] for v in m}
        u, = [v for v in m if colors[v] == C]
        self.anchor = m-{u}
        self.join(self.anchor)
        x, y = self.point(A), self.point(B)
        self.key = edge(x, y)
        self.z = facets(colors, edges) if rows is None else rows
        for f in self.z:
            self.join(f | {x, self.point(B)})
            self.join(f | {y, self.point(A)})
        self.site = cliques(self.colors, self.edges, self.r)
        if masks:
            _, intrinsic = layout(self, self.edges | {self.key})
            self.upper = [(f, v) for v in product(*[range(i, 3) for i in t]) if v != t
                          for f in self.site & intrinsic(v)]
        self.trigger = m | {y}
        arms = {j | {v} for j in w for v in (x, y)}
        self.fixed = arms-{self.trigger}
        delta = 0
        if t[A] == 1:
            self.fixed |= q
            delta = short[m, D]
        self.signal(t, (y, u), [A]+[D]*(1+delta))
        a, b, i, j = [self.point(v) for v in (A, B, A, B)]
        self.root = self.anchor | {a, b}
        self.signal(t, (a, b), [C])
        self.signal(t, (i, j), [C])
        z = self.point(C)
        self.join({a, b, z})
        self.strip(t, z, a, B, y, u)
        self.strip(t, b, z, A, i, j)
        if bit:
            z = self.point(C)
            self.join({i, j, z})
            self.strip(t, i, z, B, b, a)
            self.strip(t, j, z, A, a, b)
        base = cliques(self.colors, self.edges, self.r)
        self.fixed |= base-self.site-self.signals
        for f in self.fixed:
            self.block(f, t)
        if masks:
            for f, v in self.upper:
                self.block(f, v)
            for f in base:
                for v, n in enumerate(t):
                    if n > 1:
                        self.block(f, tuple(n-1 if k == v else 2 for k in range(self.p)))


def check(colors, edges, m, t, masks=False):
    for bit in (False, True):
        g = Circuit(colors, edges, frozenset(m), t, bit, masks)
        a, b = g.key
        adj = neighbors(g.colors, g.edges)
        assert adj[a] & adj[b] == set(range(len(colors)))
        assert {e for e in g.edges if max(e) < len(colors)} == edges
        for f in g.z:
            for x, y in ((a, b), (b, a)):
                assert any(v != x and g.colors[v] == g.colors[x] and f <= adj[v]
                           for v in adj[y])
        old, pre = layout(g, g.edges)
        _, post = layout(g, g.edges | {g.key})
        assert g.fixed <= pre(t) and not pre(t) & g.signals
        for f in (g.trigger, g.root):
            assert (f in post(t)) == bit
        assert bool((post(t) & old)-pre(t)) == bit
        if masks:
            for u in product((1, 2), repeat=g.p):
                if u != t:
                    assert post(u) & old == pre(u), (t, u)


def search_tests():
    # Above rank three an omitted tetrahedron with all its triangles is impossible.
    k4 = set(combinations(range(4), 2))
    assert not orientable(range(4), k4, {frozenset(x) for x in combinations(range(4), 3)})
    assert search(3, (1, 1, 1, 3, 1), directed=True) == (3, 3, 4)
    assert search(3, (1, 1, 1, 1, 1), directed=True) == (1, 3, 3)
    assert search(3, (1, 1, 1, 2, 1), directed=True) == (2, 2, 3)
    assert search(3, (1, 1, 1, 1, 1)) == (1, 3, 3)
    assert search(3, (2, 1, 1, 1, 1)) == (1, 1, 3)
    assert search(3, (1, 1, 1, 2, 1)) == (2, 2, 4)
    assert search(3, (2, 1, 2, 2, 2)) == (6, 6, 6)


def main():
    search_tests()
    small_links()
    # Two full triangles and a single bridge between them.
    tri = {(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 4)}
    for k in [1, 2]:
        check([C, 4, D]*2, tri, {0, 4}, (k, 1, 1, 1, 1), True)
    for k, l in [(2, 2), (3, 1)]:
        check([C, D, 4], set(combinations(range(3), 2)), {0, 2}, (k, l, 1, 1, 1))
    for r in (3, 4):
        colors = [C, D, D]+list(range(4, r+2))
        graph = {e for e in combinations(range(len(colors)), 2) if e != (1, 2)}
        check(colors, graph, set(range(len(colors)))-{1, 2}, (2, 1, 1, 2)+(1,)*(r-2), r == 3)
        # Fill r-1 slots, with one point from each non-D part, two for D.
        size = len(colors)
        colors *= r-1
        graph = {(a, b) for a, b in combinations(range(len(colors)), 2)
                 if colors[a] != colors[b] and a//size != b//size}
        m = {0} | {i*size+i+2 for i in range(1, r-1)}
        check(colors, graph, m, (1, 1, 1, 2)+(1,)*(r-2))
    # Two copies with one common D point: the bridge has one of two supports.
    colors = [C, 4, D, C, 4, D, D]
    check(colors, tri | {(i, 6) for i in [0, 1, 3, 4]}, {0, 4}, (1, 1, 1, 2, 1))
    print('PASS. 4096 links x 8 profiles and 18 physical feedback circuits.')


if __name__ == '__main__':
    import sys
    if len(sys.argv) == 1:
        main()
    else:
        # r, maximum budget, k, l, then all exterior demands
        directed = sys.argv[1] == '--directed'
        rank, limit, *values = map(int, sys.argv[2 if directed else 1:])
        print(search(rank, tuple(values), limit, directed))
