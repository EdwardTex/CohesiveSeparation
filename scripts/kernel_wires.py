"""Physical two-sided circuit tests for a recursive type kernel with a turn."""
from collections import Counter
from port_states import Circuit, Graph, Rule


class Wires(Circuit):
    def __init__(self, s):
        assert len(s.core) >= 3
        self.s = s
        r = Rule.matrix(s.k)
        self.n = n = len(s.k)
        self.port = lambda a, b: a*n+b
        self.ring = all(len(s.nb[a] & s.core) == 2 for a in s.core)
        # A port with the largest adjusted cut. Never pick an upward tree port.
        _, a, b = max((s.k[i][j] - int(len(s.inner) == 1 and i in s.core-s.inner and j in s.core),
                       i, j) for i in s.types for j in s.nb[i]
                      if j in s.children[i] or i in s.core and j in s.core)
        self.path_to = path = [a]
        while path[-1] not in s.core:
            path.append(s.parent[path[-1]])
        v = path[-1]
        self.a0, self.b0, self.v0 = a, b, v
        self.mode = 'arm'
        if b in s.core and a not in s.inner:
            self.mode = 'block' if len(s.inner) >= 2 else 'last'
            v = b
        if self.ring:
            if b in s.core:
                self.mode = 'ring'
            # Choose a direction with a branch when the template has one.
            comp = max((z for z in r.cycles if b not in s.core or self.port(a, b) in z),
                       key=lambda z: r.branch(z) is not None)
            self.start = self.port(a, b) if b in s.core else next(i for i in comp if r.src[i] == v)
            self.end = next(i for i in comp if r.dst[i] == v and i != r.rev[self.start])
        else:
            choices = s.nb[v] & s.core
            if self.mode == 'block':
                choices &= s.inner
            if b in s.core:
                choices -= {b if a == v else a}
            self.start = self.port(v, min(choices))
            self.end = r.rev[self.start]
            comp, = r.cycles
        self.branch = r.branch(comp)
        assert bool(self.branch) == (s.kind == 'P')
        self.i, self.j = r.turns(comp)[0]
        self.a = r.dst[self.i]
        Graph.__init__(self, r)
        self.pool = {i: [self.vertex(i) for _ in range(r.b)] for i in s.types}
        for i in s.types:
            for j in s.nb[i]:
                if i < j:
                    for x in self.pool[i]:
                        for y in self.pool[j]:
                            self.join(x, self.port(i, j), y)
        self.permanent = set(range(len(self.col)))

    def relay(self, arrival, outputs):
        return self.node(self.r.dst[arrival], [self.r.rev[arrival], *outputs])

    def gate(self):
        return self.relay(self.i, [self.j])

    def at(self, i, *needs):
        return self.node(i, [self.port(i, j) for j in needs])

    def link(self, u, v):
        self.join(u, self.port(self.col[u], self.col[v]), v)

    def socket(self):
        a, b, v = self.a0, self.b0, self.v0
        dst, src = self.r.dst[self.start], self.r.src[self.end]
        p = self.s.cut
        group = []
        if self.mode == 'arm':
            route = self.path_to[::-1]
            prev = None
            for j, c in enumerate(route):
                before = [route[j-1]] if j else sorted({src, dst})
                after = [route[j+1]] if j+1 < len(route) else [b]*p
                u = self.at(c, *before, *after)
                if j:
                    self.link(prev, u)
                else:
                    anchor = u
                prev = u
            group = [self.at(b, a) for _ in range(p)]
            left = right = [anchor]
        elif self.mode == 'block':
            u = self.at(a, *([b]*p))
            group = [self.at(b, a, dst) for _ in range(p)]
            left = right = group
        elif self.mode == 'last':
            u = self.at(a, *([b]*(p+1)))
            group = [self.at(b, a) for _ in range(p)]
            z = self.at(b, a, dst)
            self.link(u, z)
            left = right = [z]
        else:
            u = self.at(a, src, *([b]*p))
            # The group takes over the first station of the circular route.
            forward, = (self.s.nb[b] & self.s.core) - {a}
            group = [self.at(b, a, forward) for _ in range(p)]
            left, right = group, [u]
        for w in group[1:]:
            self.link(u, w)
        return left, right, (u, group[0], group[1:])

    def open_switch(self, sw):
        u, x, peers = sw
        self.link(u, x)
        assert len(peers) == self.s.cut-1
        assert all(self.adj[x] == self.adj[y] for y in peers)

    def attach(self, group, first, last, node, incoming=False):
        line = self.route(first, last)
        if self.mode == 'block':
            # Both boundary stations must turn away from the many equal names.
            turn = next(j for j in self.r.edges[self.start]
                        if j != self.end and self.r.dst[j] in self.s.core)
            line = (self.route(first, self.r.rev[turn]) + (last,) if incoming else
                    (first,) + self.route(turn, last))
        if incoming:
            # A separate final station keeps the arrival port private.
            mid = self.relay(line[-2], [line[-1]])
            self.chain(node, line[:-1], mid)
        else:
            mid = self.relay(line[0], [line[1]])
            self.chain(mid, line[1:], node)
        for w in group:
            self.link(mid, w)

    def begin(self, socket, root):
        first = self.start
        if self.mode == 'ring':
            first = next(j for j in self.r.edges[first] if j != self.r.rev[first] and self.r.dst[j] in self.s.core)
        self.attach(socket[0], first, self.i, root)

    def finish(self, gate, socket):
        self.attach(socket[1], self.j, self.end, gate, True)

    def logic(self, bits):
        s = self.socket()
        output, x, y = self.gate(), self.gate(), self.gate()
        self.begin(s, output)
        if self.branch:
            self.fork(output, x, y, self.branch)
        else:
            self.wire(output, x)
            self.wire(output, y)
        for z, b in zip((x, y), bits):
            if b:
                self.finish(z, s)
        return output, s[2]

    def matrix(self, incidence):
        row = [self.socket() for _ in incidence]
        col = [self.socket() for _ in incidence[0]]
        for u, line in zip(row, incidence):
            for v, bit in zip(col, line):
                if bit:
                    # Both directed routes support sockets needing both ports.
                    for a, b in ((u, v), (v, u)):
                        z = self.gate()
                        self.begin(a, z)
                        self.finish(z, b)
        return [u[2] for u in row+col]
