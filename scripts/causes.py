"""Independent Core, Truss and Clique answers on the same signed graph.

All edges have signs determined by a single bipartition. Each switch adds
one negative edge. Graph sizes are polynomial in the explicit circuits.
"""
from itertools import combinations, count

from bipartite_gates import incidence


def edge(x, y):
    assert x != y
    return (x, y) if x < y else (y, x)


def cone_input(asks, inputs):
    """A 3-core ring network with permanent input endpoints identified."""
    cells, keys, marks, _ = incidence(asks, inputs, 3, 3)
    fixed = {u for u, _ in keys}
    if not fixed:
        # A permanent row for the shared center even on a constant instance.
        cells.update((i, j) for i in (-1, -2, -3) for j in (-4, -5, -6))

    def row(x):
        return -1 if x in fixed else x

    return {(row(x), y) for x, y in cells-set(keys)}, [y for _, y in keys], marks[0]


def choices(n, clauses, padding=0):
    """One truth-value class per variable and one occurrence class per clause.

    A positive integer denotes true. A negative integer denotes false.
    """
    assert all(1 <= abs(v) <= n for c in clauses for v in c)
    return [[i, -i] for i in range(1, n+1)]+list(clauses)+[[0]]*padding


class Shared:
    def __init__(self, m, core, truss, variables, clauses):
        """Gate zero is the output. Gates 1 through m have input switches."""
        self.ids = count()
        self.side = {}
        self.base = set()
        self.x = self.fresh(0)
        self.y = [self.fresh(1) for _ in range(m)]
        self.switches = [edge(self.x, v) for v in self.y]
        self.core_port = self.build_core(core)
        self.truss_port = self.build_truss(truss)
        assert variables >= m
        groups = choices(variables, clauses, max(0, 6-variables-len(clauses)))
        self.k = len(groups)+1
        earlier = []
        for i, part in enumerate(groups):
            here = []
            for lit in part:
                if i < m and lit > 0:
                    v = self.y[i]
                else:
                    v = self.fresh(1)
                    self.link(self.x, v)
                for u, label in earlier:
                    if not lit or lit != -label:
                        self.link(u, v)
                here.append((v, lit))
            earlier += here
        assert not set(self.switches) & self.base

    def fresh(self, side=1):
        i = next(self.ids)
        self.side[i] = side
        return i

    def link(self, a, b):
        self.base.add(edge(a, b))

    def clique(self, points):
        self.base.update(edge(a, b) for a, b in combinations(points, 2))

    def permanent(self, a, b):
        self.clique([a, b]+[self.fresh() for _ in range(3)])

    def build_core(self, asks):
        cells, inputs, mark = cone_input(asks, range(1, len(self.y)+1))
        rows, cols = map(set, zip(*cells))
        assert not rows & cols and -1 in rows
        loc = {-1: self.x, **dict(zip(inputs, self.y))}
        for i in sorted((rows | cols)-loc.keys()):
            loc[i] = self.fresh(int(i in cols))
        for i, j in cells:
            self.link(loc[i], loc[j])
        for x in loc.values():
            # An independent balanced K6 pays just one positive incidence.
            pad = [self.fresh(c) for c in (0, 1) for _ in range(3)]
            self.clique(pad)
            self.link(x, pad[3*self.side[x]])
        return loc[mark]

    def build_truss(self, asks):
        cells, inputs, mark = cone_input(asks, range(1, len(self.y)+1))
        loc = {-1: self.x}
        for i in sorted(set().union(*map(set, cells))-{-1}):
            loc[i] = self.fresh()
        hub = self.fresh()
        for i in loc.values():
            self.link(hub, i)
        self.permanent(hub, self.x)
        for i, j in cells:
            self.permanent(loc[i], loc[j])
        for i, y in zip(inputs, self.y):
            z = loc[i]
            self.link(self.x, z)
            self.permanent(y, z)
            u = self.fresh()
            self.permanent(self.x, u)
            self.permanent(u, z)
            # xy is supported when present. Its three private neighbors
            # are on y's side and cannot contribute negative Core degree.
            self.clique([self.x, y]+[self.fresh() for _ in range(3)])
            self.base.remove(edge(self.x, y))
        return edge(hub, loc[mark])

    def snapshot(self, mask):
        return self.base | {p for i, p in enumerate(self.switches) if mask >> i & 1}


def minimal(values):
    """All minimal true masks of a monotone truth table, including zero."""
    return {s for s, v in enumerate(values)
            if v and all(not values[s ^ (1 << j)] for j in range(s.bit_length()) if s >> j & 1)}


def alone(values):
    """Test certificate size at most one with just one nonsingleton lookup."""
    m = len(values).bit_length()-1
    residual = sum(1 << j for j in range(m) if not values[1 << j])
    return values[0] or not values[residual]


class PairIndex:
    """Insertion-only bitset index given correct empty, singleton and pair bits."""
    def __init__(self, m, table):
        self.now = table(0)
        self.seen = 0
        self.single = [table(1 << i) for i in range(m)]
        self.near = [sum(1 << j for j in range(m) if j != i and table(1 << i | 1 << j))
                     for i in range(m)]

    def insert(self, i):
        assert not (self.seen >> i) & 1
        self.now = self.now or self.single[i] or bool(self.near[i] & self.seen)
        self.seen |= 1 << i
        return self.now
