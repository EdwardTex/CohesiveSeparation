"""Two-ended records. The state is a port, the message also names the actual pair."""
from collections import Counter
from itertools import combinations


class Rule:
    def __init__(self, src, rev, k):
        self.src, self.rev, self.k = tuple(src), tuple(rev), tuple(k)
        self.ports = range(len(k))
        assert len(src) == len(rev) == len(k) and len(k)
        for i in self.ports:
            assert rev[i] in self.ports and rev[rev[i]] == i
            assert isinstance(k[i], int) and k[i] >= 0
        self.b = max(k)
        self.dst = tuple(src[j] for j in rev)
        self.out = {a: tuple(i for i in self.ports if src[i] == a and k[i]) for a in src}
        self.edges = {i: {j: self.slots(i, j) for j in self.out[self.dst[i]]
                          if self.slots(i, j)} if k[i] else {} for i in self.ports}
        reach = [set(self.edges[i]) for i in self.ports]
        for j in self.ports:
            for r in reach:
                if j in r:
                    r.update(reach[j])
        self.cycles = {frozenset(j for j in reach[i] if i in reach[j])
                       for i in self.ports if i in reach[i]}

    @classmethod
    def matrix(cls, k):
        n = len(k)
        assert all(len(row) == n for row in k)
        return cls([a for a in range(n) for _ in range(n)],
                   [b*n + a for a in range(n) for b in range(n)],
                   [z for row in k for z in row])

    def slots(self, i, j):
        return max(0, self.k[j] - int(j == self.rev[i]))

    def turns(self, s):
        return [(i, j) for i in s for j in self.edges[i]
                if j in s and j != self.rev[i]]

    def branch(self, s):
        for i in s:
            v = [j for j, m in self.edges[i].items() if j in s for _ in range(min(m, 2))]
            if len(v) > 1:
                return i, v[0], v[1]
        return None

    def kind(self, s):
        return 'P' if self.branch(s) else 'NL' if self.turns(s) else 'L'

    def classify(self):
        return max(('AC0', *(self.kind(s) for s in self.cycles)),
                   key=('AC0', 'L', 'NL', 'P').index)

    def switches(self, s):
        """(arrival, forward, maximum port, next two forward turns or None)."""
        for i, j in self.turns(s):
            for q in self.out[self.dst[i]]:
                if self.k[q] != self.b or q == self.rev[i]:
                    continue
                if q != j:
                    yield i, j, q, None
                    continue
                for a, b in self.turns(s):
                    if a == j:
                        for c, d in self.turns(s):
                            if c == b:
                                yield i, j, q, (b, d)

    def path(self, start, goal):
        """Return a positive length path after start, including goal."""
        routes, seen = [(start,)], {start}
        for route in routes:
            for j in self.edges[route[-1]]:
                if j == goal:
                    return route[1:] + (j,)
                if j not in seen:
                    routes.append(route + (j,))
                    seen.add(j)
        raise ValueError('no positive length path')


class Graph:
    def __init__(self, r):
        self.r = r
        self.col = []
        self.adj = []

    def vertex(self, a):
        self.col.append(a)
        self.adj.append({})
        return len(self.col) - 1

    def join(self, u, i, v):
        assert u != v and v not in self.adj[u]
        assert (self.col[u], self.col[v]) == (self.r.src[i], self.r.dst[i])
        self.adj[u][v], self.adj[v][u] = i, self.r.rev[i]

    def peel(self):
        r = self.r
        s = set(range(len(self.col)))
        while True:
            new = set()
            for u in s:
                c = Counter(i for v, i in self.adj[u].items() if v in s)
                if all(c[j] >= r.k[j] for j in r.out[self.col[u]]):
                    new.add(u)
            if new == s:
                return s
            s = new

    def messages(self):
        r = self.r
        current = {(u, v) for u, a in enumerate(self.adj) for v, i in a.items() if r.k[i]}
        while True:
            counts = [Counter() for _ in self.col]
            for u, v in current:
                counts[u][self.adj[u][v]] += 1
            new = set()
            for u, v in current:
                i = self.adj[u][v]
                if all(counts[v][j] - int(j == r.rev[i] and (v, u) in current)
                       >= r.slots(i, j) for j in r.out[self.col[v]]):
                    new.add((u, v))
            if new == current:
                return {u for u, a in enumerate(self.col)
                        if all(counts[u][i] >= r.k[i] for i in r.out[a])}
            current = new

    def positions(self, a):
        """Build the fixed positions and pair constraints for a root type."""
        r = self.r
        if r.cycles:
            raise ValueError("the global template must be acyclic")
        types, parent, unequal = [a], {}, set()
        for x, t in enumerate(types):
            for j in r.out[t]:
                count = r.k[j] if not x else r.slots(parent[x][1], j)
                siblings = []
                for _ in range(count):
                    y = len(types)
                    types.append(r.dst[j])
                    parent[y] = (x, j)
                    if x and j == r.rev[parent[x][1]]:
                        unequal.add((parent[x][0], y))
                    siblings.append(y)
                unequal.update(combinations(siblings, 2))
        return types, parent, unequal

    def cliques(self, a):
        """Enumerate the full cliques of the implicit position graph."""
        types, parent, unequal = self.positions(a)
        def visit(f):
            y = len(f)
            if y == len(types):
                yield f
                return
            for v, b in enumerate(self.col):
                if b != types[y] or any(f[i] == v for i, j in unequal if j == y):
                    continue
                if y:
                    x, port = parent[y]
                    if self.adj[f[x]].get(v) != port:
                        continue
                yield from visit(f + (v,))
        return visit(())


class Circuit(Graph):
    """Generate physical two-ended wires on a simple host, including reversals."""

    def __init__(self, r, arrival, forward):
        super().__init__(r)
        self.i, self.j = arrival, forward
        self.a = r.dst[arrival]
        assert r.src[forward] == self.a and forward != r.rev[arrival]
        m = 2 * (len(r.k) + 1) * r.b + 1
        self.pool = {a: [self.vertex(a) for _ in range(m)] for a in r.out}
        for i in r.ports:
            if i > r.rev[i]:
                continue
            for x, u in enumerate(self.pool[r.src[i]]):
                for z in range(1, r.b + 1):
                    self.join(u, i, self.pool[r.dst[i]][(x+i*r.b+z) % m])
        self.permanent = set(range(len(self.col)))

    def node(self, a, missing):
        u = self.vertex(a)
        counts = Counter(missing)
        assert all(self.r.src[j] == a and c <= self.r.k[j] for j, c in counts.items())
        used = Counter()
        for j in self.r.out[a]:
            b = self.r.dst[j]
            for _ in range(self.r.k[j] - counts[j]):
                self.join(u, j, self.pool[b][used[b]])
                used[b] += 1
        return u

    def gate(self, side=None):
        return self.node(self.a, [self.j] + ([] if side is None else [side]*self.r.b))

    def route(self, p, dest):
        line = (p,) + self.r.path(p, dest)
        while len(line) < 3:
            line += self.r.path(dest, dest)
        return line

    def relay(self, arrival, outputs):
        back = self.r.rev[arrival]
        missing = list(outputs) + ([back] if back in outputs else [])
        return self.node(self.r.dst[arrival], missing)

    def chain(self, u, line, v, cut=False):
        first = None
        for i, j in zip(line, line[1:]):
            w = self.relay(i, [j])
            if first is None:
                first = w
            if not cut or first != w:
                self.join(u, i, w)
            u = w
        self.join(u, line[-1], v)
        return first

    def wire(self, u, v):
        self.chain(u, self.route(self.j, self.i), v)

    def fork(self, u, v, w, branch):
        k, p, q = branch
        x = self.relay(k, [p, q])
        self.chain(u, self.route(self.j, k), x)
        for port, gate in ((p, v), (q, w)):
            self.chain(x, self.route(port, self.i), gate)

    def control(self, output, switch):
        """Return the root, missing edge in order and post-edit peers."""
        if switch is None:
            u = self.gate()
            w = self.chain(u, self.route(self.j, self.i), output, cut=True)
            return u, (u, self.j, w), []
        i, j, q, turns = switch
        assert (i, j) == (self.i, self.j)
        r = self.r
        u = self.node(self.a, [q]*r.b + ([] if q == j else [j]))
        if q != j:
            self.wire(u, output)
            group = [self.node(r.dst[q], []) for _ in range(r.b)]
            self.permanent.update(group)
        else:
            b, d = turns
            group = [self.node(r.dst[q], [b]) for _ in range(r.b)]
            merge = self.relay(b, [d])
            for x in group:
                self.join(x, b, merge)
            self.chain(merge, self.route(d, i), output)
        for x in group[1:]:
            self.join(u, q, x)
        return u, (u, q, group[0]), group[1:]


class Stream(Graph):
    """Incremental message publication for an acyclic rule, from an empty host."""

    def __init__(self, rule, labels):
        if rule.cycles:
            raise ValueError("messages from below require an acyclic rule")
        super().__init__(rule)
        for a in labels:
            self.vertex(a)
        self.live = {v for v, a in enumerate(labels) if not rule.out[a]}
        self.paid = [Counter() for _ in labels]
        self.sent = set()
        self.queue = []

    def consider(self, u, v):
        # Is v able to serve u, excluding u itself on the reverse port?
        r = self.r
        i = self.adj[u][v]
        if (u, v) in self.sent or not r.k[i]:
            return
        if all(self.paid[v][j] - int(j == r.rev[i] and (v, u) in self.sent)
               >= r.slots(i, j) for j in r.out[self.col[v]]):
            self.sent.add((u, v))
            self.paid[u][i] += 1
            if self.paid[u][i] <= r.k[i]:
                self.queue.append(u)

    def insert(self, u, i, v):
        self.join(u, i, v)
        before = len(self.live)
        self.consider(u, v)
        self.consider(v, u)
        while self.queue:
            x = self.queue.pop()
            if all(self.paid[x][j] >= self.r.k[j] for j in self.r.out[self.col[x]]):
                self.live.add(x)
            for w in self.adj[x]:
                self.consider(w, x)
        return len(self.live) > before
