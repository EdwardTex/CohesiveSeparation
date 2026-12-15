"""Fixed profile (2,1,...,1), one birth and no losses per insertion.

The fast path maintains all membership bits until the first positive flag.
After a positive step we rebuild. For worst-case dictionary access the
proof uses polynomial direct addressing. Here we use Python sets.
"""
from itertools import combinations, product
from math import isqrt
from types import SimpleNamespace

from check_one_birth import edge, neighbors, layout


class Common:
    def __init__(self, colors, edges, bound):
        self.colors = colors
        self.cut = isqrt(bound)+1
        self.adj = neighbors(colors, edges)
        self.heavy, self.pairs = set(), {}
        for v, pool in enumerate(self.adj):
            if len(pool) >= self.cut:
                self.promote(v)

    def promote(self, v):
        for w in self.heavy:
            self.pairs[edge(v, w)] = {self.colors[z]: z for z in self.adj[v]
                                      if z in self.adj[w]}
        self.heavy.add(v)

    def insert(self, a, b):
        # Under the promise each common vertex has a different color.
        if a in self.heavy and b in self.heavy:
            common = set(self.pairs[edge(a, b)].values())
        else:
            common = self.adj[a] & self.adj[b]
        for x, y in ((a, b), (b, a)):
            if x in self.heavy:
                for w in self.heavy:
                    if w != x and y in self.adj[w]:
                        self.pairs[edge(x, w)][self.colors[y]] = y
        self.adj[a].add(b)
        self.adj[b].add(a)
        for v in (a, b):
            if v not in self.heavy and len(self.adj[v]) >= 2*self.cut:
                self.promote(v)
        return common | {a, b}


class Stream:
    def __init__(self, host, edges, bound, given=False):
        self.host, self.edges = host, set(edges)
        self.common = None if given else Common(host.colors, edges, bound)
        self.profile = (2,)+(1,)*(host.p-1)
        self.rebuild()

    def rebuild(self):
        self.live = layout(self.host, self.edges)[1](self.profile)

    def insert(self, key, facet=None):
        a, b = key
        if self.common is not None:
            facet = self.common.insert(a, b)
        self.edges.add(key)
        if len(facet) != self.host.p or 0 not in (self.host.colors[a], self.host.colors[b]):
            return False
        near = {frozenset(f) for f in combinations(facet, self.host.r)}
        if any(f not in self.live for f in near if a not in f or b not in f):
            self.rebuild()
            return True
        self.live.update(near)
        return False


def base(r, p, mat):
    # Vertex order: rows, backup A, hub b, backup B, columns, c0, dummies.
    n = len(mat)
    colors = [0]*(n+1)+[1]*2+[2]*(n+1)+list(range(3, p))
    b, start, c0 = n+1, n+3, 2*n+3
    edges = {edge(i, start+j) for i in range(n) for j in range(n) if mat[i][j]}
    edges.update(edge(n, j) for j in range(start, c0+1))
    edges.update({edge(b, n), edge(b, c0)})
    edges.update(edge(b+1, j) for j in range(c0+1) if colors[j] != 1)
    edges.update(edge(i, j) for i in range(c0+1, len(colors)) for j in range(i))
    return SimpleNamespace(r=r, p=p, colors=colors), edges


def trial(r, p, mat, u, v):
    host, edges = base(r, p, mat)
    n, b = len(mat), len(mat)+1
    bound = len(edges)+2*n
    raw, known = [Stream(host, edges, bound, mode) for mode in (False, True)]
    rows = [(i, sum(m*z for m, z in zip(mat[i], v))) for i in range(n) if u[i]]
    edits = [(j+n+3, 0) for j in range(n) if v[j]]+rows
    probe = frozenset([b]+list(range(2*n+4, 2*n+4+r-1)))
    assert probe not in raw.live
    hit = False
    for x, matches in edits:
        if matches > 1:
            return 'outside'
        key = edge(b, x)
        adj = neighbors(host.colors, edges)
        common = adj[b] & adj[x]
        assert len(common) == p-2-(x < n and not matches)
        assert all(common-{y} <= adj[y] for y in common)
        for y, z in ((b, x), (x, b)):
            assert any(host.colors[w] == host.colors[y] and w != y and common <= adj[w]
                       for w in adj[z])
        old, before = layout(host, edges)
        edges.add(key)
        live = layout(host, edges)[1](raw.profile)
        want = bool((live & old)-before(raw.profile))
        if not hit or not matches:
            assert want == bool(matches)
        assert raw.insert(key) == known.insert(key, common | {x, b}) == want
        assert raw.live == known.live == live
        hit |= want
        assert (probe in live) == hit
    return 'positive' if hit else 'negative'


def main():
    counts = dict(positive=0, negative=0, outside=0)
    bits = list(product(range(2), repeat=2))
    for r, p in [(2, 4), (2, 5), (3, 5)]:
        for a, b, u, v in product(bits, repeat=4):
            counts[trial(r, p, [a, b], u, v)] += 1
    assert all(counts.values())
    print('PASS. All 2x2 inputs, raw and given facets, legal prefixes.', counts)
    # Force promotions, including updates to existing heavy pairs.
    n = 80
    order = [(x, y) for x in range(2) for y in range(2, n)] + [(0, 1)]
    finder = Common(list(range(n)), set(), len(order))
    for x, y in order:
        expect = (finder.adj[x] & finder.adj[y]) | {x, y}
        assert finder.insert(x, y) == expect
    assert {0, 1} <= finder.heavy


if __name__ == '__main__':
    main()
