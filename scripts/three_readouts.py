"""Ordinary graphs for fixed subtree queries and arbitrary row incidences.

All vertices have integer names. An update adds exactly one unlabelled edge.
"""
from itertools import combinations
from tree_probes import ancestors


def edge(x, y):
    assert x != y
    return min(x, y), max(x, y)


class Host:
    def __init__(self, m, width, slack):
        self.width = width
        self.n = 0
        self.edges = set()
        self.observers = [self.new() for _ in range(m)]
        self.fillers = [self.new() for _ in range(width+slack+2)]
        self.p = set(self.observers+self.fillers)
        self.edges.update(combinations(sorted(self.p), 2))
        self.switch = []
        self.groups = []
        self.padding = {}
        self.spine = set()

    def new(self):
        self.n += 1
        return self.n-1

    def attach(self, group, readers):
        row = {self.observers[i] for i in readers}
        assert len(row) <= self.width-2
        row.update(self.fillers[:self.width-len(row)])
        for x in group:
            self.edges.update(edge(x, y) for y in row)
            self.padding[x] = row

    def join(self, a, b):
        self.spine.add(edge(a, b))

    def graph(self, marked):
        return self.edges | self.spine | {edge(*self.switch[i][:2]) for i in marked}


class TreeHost(Host):
    """Each mark creates two maximal cliques. The first carries ancestor incidences."""
    def __init__(self, parent, frozen=False):
        paths = [set(ancestors(parent, v)) for v in range(len(parent))]
        super().__init__(len(parent), max(map(len, paths))+2, 3)
        self.frozen = frozen
        self.hub = self.new()
        self.q = {self.hub} | {self.new() for _ in range(self.width+4)}
        self.edges.update(combinations(sorted(self.q), 2))
        self.points = []
        for i, path in enumerate(paths):
            v, u, w, x = group = [self.new() for _ in range(4)]
            self.points.append(v)
            if i:
                self.join(v, self.points[parent[i]])
            self.join(v, u)
            self.join(u, w)
            self.join(v, x)
            self.switch.append((x, w, u))
            if frozen:
                f, g = self.new(), self.new()
                group.extend([f, g])
                for a, b in [(f, x), (f, u), (g, v), (g, w)]:
                    self.join(a, b)
            self.attach(group, path)
            self.groups.append(group)
        top = [self.new() for _ in range(4)]
        self.attach(top, [])
        for i, v in enumerate(top):
            self.join(v, top[i-1])
        self.join(top[0], self.points[0])
        self.edges.update(edge(self.hub, v) for v in self.padding)


class FrozenRows(Host):
    """Arbitrary row sets, arbitrary fixed positive peer promise, one birth."""
    def __init__(self, columns, rows, peers=1):
        assert peers >= 1
        self.d = d = peers+1
        super().__init__(columns, 2+max(map(len, rows), default=0), d)
        for row in rows:
            a = [self.new() for _ in range(d+1)]
            b = [self.new() for _ in range(d+1)]
            self.attach(a+b, row)
            self.groups.append(a+b)
            self.switch.append((a[0], b[0], a[1]))
            for i, u in enumerate(a):
                for j, v in enumerate(b):
                    if not (i == j and i in (0, d)):
                        self.join(u, v)
