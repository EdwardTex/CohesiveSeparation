"""One optional star and a positive multipartite profile for every program index.

Rows are monotone gates in topological order. ('bit', i, b) reads index bit i
with polarity b. ('in', j) reads batch bit j. Other gates use ('and', *args)
or ('or', *args) with earlier gate indices. The last gate must be false on the
empty batch for each index.
"""
from itertools import product
from check_parts import edge
from three_profiles import rainbow


class Program:
    def part(self):
        self.p += 1
        return self.p-1

    def vertex(self, c):
        v = len(self.colors)
        self.colors.append(c)
        self.caps[v] = {}
        return v

    def link(self, u, v):
        assert self.colors[u] != self.colors[v]
        self.edges.add(edge(u, v))

    def __init__(self, n, m, program):
        self.p = 0
        self.colors, self.edges, self.caps = [], set(), {}
        self.out, self.key, self.guard, self.spare = [self.part() for _ in range(4)]
        self.pairs = [(self.part(), self.part()) for _ in range(n)]
        o = self.vertex(self.out)
        self.o = o
        guard = self.vertex(self.guard)
        self.link(o, guard)
        self.caps[o][self.guard] = 0
        x = self.vertex(self.key)
        slack = []
        for a, b in self.pairs:
            check = self.part()
            self.caps[o][check] = 0
            for color in (a, b):
                z = self.vertex(check)
                self.caps[z][color] = 1
                self.link(o, z)
            z = self.vertex(self.key)
            slack.append(z)
            self.caps[z] = {a: 1, b: 1}
        self.keys = [None]*m

        def logic(color):
            v = self.vertex(color)
            self.link(o, v)
            self.caps[v][self.out] = 0
            return v

        nodes = []
        for op, *args in program:
            g = logic(self.part())
            if op == 'in':
                j, = args
                assert self.keys[j] is None
                self.keys[j] = edge(x, g)
                self.caps[g][self.key] = 0
                for z in slack:
                    self.link(g, z)
            elif op == 'bit':
                i, b = args
                self.caps[g][self.pairs[i][b]] = 1
            else:
                assert op in ('and', 'or')
                groups = [args] if op == 'or' else [[i] for i in args]
                for group in groups:
                    part = self.part()
                    self.caps[g][part] = 0
                    for i in group:
                        port = logic(part)
                        self.link(g, port)
                        self.link(port, nodes[i])
                        self.caps[port][self.colors[nodes[i]]] = 0
            nodes.append(g)
        assert all(self.keys)
        self.caps[o][self.colors[nodes[-1]]] = 0
        data = {j for pair in self.pairs for j in pair}
        self.caps[guard] = {j: 1 for j in range(self.p) if j not in data | {self.out}}
        self.raw = self.edges.copy()
        self.count = len(self.colors)
        for v in range(self.count):
            self.install(v, self.caps[v])

    def install(self, v, caps):
        shores = []
        for _ in range(2):
            side = []
            for j in range(self.p):
                side.append([len(self.colors), len(self.colors)+1])
                self.colors.extend((j, j))
            shores.append(side)
        for i, left in enumerate(shores[0]):
            for j, right in enumerate(shores[1]):
                if i != j:
                    self.edges.update(edge(a, b) for a, b in product(left, right))
            if i != self.colors[v]:
                for u in left[:caps.get(i, 2)]:
                    self.link(v, u)

    def cone(self):
        """Raw cone, excluding optional bases, before private protection."""
        h = len(self.colors)
        return self.colors+[self.p], self.edges | {edge(h, v) for v in range(h)}

    def protected(self):
        """Stream triangle-protection blocks. The final block sizes can be large."""
        colors, raw = self.cone()
        yield colors, raw
        for u, v in self.keys:
            for j in range(self.p+1):
                if j not in (colors[u], colors[v]):
                    for _ in range(2):
                        w = len(colors)
                        colors.append(j)
                        for z in (u, v):
                            yield colors, rainbow(colors, self.p+1, edge(z, w))
        for f in sorted(self.edges):
            yield colors, rainbow(colors, self.p+1, f)
