"""Two independent star edges per input in a simple undirected graph.

Gate 0 outputs the circuit. Gates 1..m are distinct inputs. A gate's
requirements are lists of alternative suppliers, as in bipartite_gates.
"""
from itertools import combinations, count, product

from causes import choices, cone_input, edge


class StarPair:
    def fresh(self):
        return next(self.ids)

    def points(self, n):
        return [self.fresh() for _ in range(n)]

    def link(self, a, b):
        self.base.add(edge(a, b))

    def parts(self, *parts):
        for p, q in combinations(parts, 2):
            self.base.update(edge(u, v) for u, v in product(p, q))

    def high(self, a, b, d=3):
        self.parts([a]+self.points(d-1), [b]+self.points(d-1), self.points(d))

    def low(self, a, b):
        self.base.update(edge(u, v) for u, v in combinations([a, b]+self.points(2), 2))

    def ring(self, asks):
        # Add one output requirement per gate, including the output itself.
        cells, cols, probe = cone_input([row+[[0]] for row in asks], range(1, self.m+1))
        loc = {-1: self.x}
        for j in sorted(set().union(*cells)-{-1}):
            loc[j] = self.fresh()
        return (loc[probe], [loc[j] for j in cols], list(loc.values()),
                [(loc[i], loc[j]) for i, j in sorted(cells)])

    def __init__(self, m, core, truss, variables, clauses):
        assert variables >= m
        self.m = m
        self.ids = count()
        self.base = set()
        self.x = x = self.fresh()
        self.y = self.points(m)
        self.keys = [edge(x, a) for a in self.y]
        self.core_network(core)
        q, z, nodes, cells = self.ring(truss)
        h = self.fresh()
        self.truss_port = edge(h, q)
        for a, b in cells:
            self.high(a, b)
        for v in nodes:
            if v == x:
                self.high(h, x)
            else:
                self.low(h, v)
        for a, b in zip(self.y, z):
            self.low(x, b)
            self.high(a, b)
            u = self.fresh()
            self.high(x, u)
            self.high(u, b)
        self.selector(variables, clauses)
        assert not set(self.keys+self.core_keys) & self.base

    def core_network(self, core):
        self.core_port, w, _, cells = self.ring(core)
        self.base.update(edge(a, b) for a, b in cells)
        self.core_keys = [edge(self.x, a) for a in w]

    def protect_key(self, u, v, d):
        # The two blocks meet only on an independent part.
        shared = self.points(d)
        for a in (u, v):
            self.parts([a]+self.points(d-1), self.points(d), shared)

    def selector(self, n, clauses):
        parts = choices(n, clauses, max(0, 4-n-len(clauses)))
        self.k = len(parts)+1
        # D bounds the number of other selector vertices for any pair.
        d = self.d = max(4, sum(map(len, parts))-1)
        prior = [(self.x, 0)]
        for i, part in enumerate(parts):
            group = []
            for label in part:
                switch = i < self.m and label > 0
                v = self.y[i] if switch else self.fresh()
                for u, other in prior:
                    if switch and u == self.x:
                        self.protect_key(u, v, d)
                    elif not label or label != -other:
                        self.high(u, v, d)
                group.append((v, label))
            prior += group
        for v, _ in prior:
            self.parts([v]+self.points(2*d-1), self.points(2*d))

    def snapshot(self, a, b=None):
        if b is None:
            b = a
        result = self.base.copy()
        for mask, keys in ((a, self.core_keys), (b, self.keys)):
            result.update(e for i, e in enumerate(keys) if mask >> i & 1)
        return result



class PairQuery(StarPair):
    """Fixed 5-clique selector for an arbitrary bipartite pair relation."""

    def __init__(self, m, core, truss, cut, pairs):
        self.pairs = set(pairs)
        assert 0 <= cut <= m and all(0 <= i < cut <= j < m for i, j in self.pairs)
        super().__init__(m, core, truss, m, ())

    def selector(self, n, clauses):
        self.k = 5
        d = self.d = max(4, self.m+1)
        left, right = self.points(2)
        self.high(left, right, d)
        for v in [self.x]+self.y:
            for a in (left, right):
                self.high(a, v, d)
        for i, j in self.pairs:
            self.high(self.y[i], self.y[j], d)
        for v in self.y:
            self.protect_key(self.x, v, d)
        for v in [self.x, left, right]+self.y:
            self.parts([v]+self.points(2*d-1), self.points(2*d))
