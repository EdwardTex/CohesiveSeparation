"""One-edit feedback switches in a type SCC containing a one-way request."""
from port_states import Circuit, Graph
from mixed_ports import port_rule


def path(model, start, targets, forbid=None):
    seen = {start}
    todo = [[start]]
    for row in todo:
        x = row[-1]
        if x in targets:
            return row
        for y in sorted(model.need[x] - seen):
            if (x, y) != forbid:
                seen.add(y)
                todo.append(row+[y])


def cycle(model, a, b):
    """A simple directed cycle of length at least three starting a,b."""
    if b in model.need[a]:
        route = path(model, b, {a}, (b, a))
        if route:
            return [a]+route[:-1]


class Feedback(Circuit):
    def __init__(self, model, a, b):
        block = model.at[a]
        assert block.mixed and model.k[a][b]
        self.k, self.q = model.k, model.k[a][b]
        self.ab = a, b
        r = port_rule(self.k)
        Graph.__init__(self, r)
        self.port = {(r.src[i], r.dst[i]): i for i in r.ports}
        self.pool = {x: [self.vertex(x) for _ in range(r.b)] for x in r.out}
        for x in model.types:
            for y in model.nb[x]:
                if x < y:
                    for u in self.pool[x]:
                        for v in self.pool[y]:
                            self.link(u, v)
        self.permanent = set(range(len(self.col)))
        ring = cycle(model, a, b)
        if ring:
            self.mode = 'forward'
        elif (rev := cycle(model, b, a)):
            self.mode = 'reverse'
            ring = rev[-1:]+rev[:-1]
        else:
            targets = {a, b} & block.types
            choices = []
            for x in block.types:
                for y in model.need[x] & block.types:
                    c = cycle(model, x, y)
                    if c:
                        choices.append((path(model, x, targets), c))
            self.arm, ring = min(choices, key=lambda e: (len(e[0]), e))
            self.mode = 'tail' if self.arm[-1] == a else 'head'
        self.a, self.ring = ring[0], ring
        self.i, self.j = self.port[ring[-1], ring[0]], self.port[ring[0], ring[1]]
        comp, = (c for c in r.cycles if self.i in c)
        self.branch = r.branch(comp)
        assert r.kind(comp) == block.kind and self.j in comp

    def link(self, u, v):
        self.join(u, self.port[self.col[u], self.col[v]], v)

    def at(self, a, *slots):
        return self.node(a, [self.port[a, i] for i in slots])

    def switch(self, output):
        a, b = self.ab
        q, c = self.q, self.ring
        if self.mode == 'forward':
            root = u = self.at(a, *([b]*q))
            group = [self.at(b, c[2]) for _ in range(q)]
            z = self.at(c[2], c[3 % len(c)])
            for x in group:
                self.link(x, z)
            self.chain(z, self.route(self.port[c[2], c[3 % len(c)]], self.i), output)
        elif self.mode == 'reverse':
            root = self.gate()
            group = [self.at(b, a) for _ in range(q)]
            for x in group:
                self.link(root, x)
            nxt = c[3 % len(c)]
            u = self.at(a, nxt, *([b]*q))
            self.chain(u, self.route(self.port[a, nxt], self.i), output)
        else:
            arm = self.arm
            endpoint = arm[-1]
            other = b if endpoint == a else a
            # Root sits on the ring. In the head case it can itself be a group.
            strand = []
            for j, v in enumerate(arm):
                slots = [arm[j-1]] if j else [c[1]]
                if j+1 < len(arm):
                    slots.append(arm[j+1])
                else:
                    slots.extend([other]*(q if v == a else 1))
                nodes = [self.at(v, *slots) for _ in range(q if v == b else 1)]
                if strand:
                    for x in nodes:
                        self.link(strand[-1][0], x)
                strand.append(nodes)
            if endpoint == a:
                u = strand[-1][0]
                group = [self.at(b, a) if self.k[b][a] else self.at(b) for _ in range(q)]
                if not self.k[b][a]:
                    self.permanent.update(group)
            else:
                u = self.at(a, *([b]*q))
                group = strand[-1]
            # For a replicated ring station the previous and next stations turn.
            if endpoint == b and len(arm) == 1:
                root = self.gate()
                entry = self.at(c[-1], b)
                self.chain(root, self.route(self.j, self.port[c[-2], c[-1]]), entry)
                for x in group:
                    self.link(entry, x)
                z = self.at(c[1], c[2])
                for x in group:
                    self.link(x, z)
                self.chain(z, self.route(self.port[c[1], c[2]], self.i), output)
            else:
                root = strand[0][0]
                self.wire(root, output)
        for x in group[1:]:
            self.link(u, x)
        return root, (u, group[0], group[1:])

    def activate(self, edit):
        u, x, peers = edit
        self.link(u, x)
        assert len(peers) == self.q-1 and all(self.adj[x] == self.adj[w] for w in peers)
