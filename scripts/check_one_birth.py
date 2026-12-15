"""Build actual multipartite graphs. Reconstruct all cliques and peel selected profiles."""
from itertools import combinations, product
from check_parts import edge, peel


class Graph:
    # A,B,C, optional further colors, then r-1 singleton anchor colors.
    def __init__(self, r, p, k, l, demands, links, switches, split_low=False):
        assert p >= r+2 and k >= max(2, l) and l >= 1
        self.r, self.p = r, p
        self.high = (k, l)+(1,)*(p-2)
        self.colors, self.edges, self.keys = [], set(), []
        self.size = p-r+1
        self.anchor = frozenset(self.point(i) for i in range(self.size, p))
        self.join(self.anchor)
        self.logical = set()
        self.off = set()
        self.forced = []
        self.gates = [self.node(2) for _ in demands]
        self.outputs = []
        for t, v in zip(demands, self.gates):
            self.pad(v, 0, k-t)
            self.pad(v, 1, l)
            self.extra(v)
        for i, j in links:
            a, b = self.node(0), self.node(1)
            self.join([a, self.gates[i]])
            self.join([a, b])
            self.join([b, self.gates[j]])
            self.pad(a, 1, l-1)
            self.pad(b, 0, k-1)
            self.extra(a)
            self.extra(b)
        self.mask = set()
        for i in switches:
            a = self.node(0)
            self.join([a, self.gates[i]])
            self.pad(a, 1, l-1)
            self.extra(a)
            x, y = self.node(0, True), self.node(1)
            self.join([a, y])
            self.outputs.append(y)
            aux = {self.node(c, True) for c in range(2, self.size)}
            back_a = self.node(0, k >= 3 or (l == 1 and not split_low))
            back_b = self.node(1, True)
            self.pad(y, 0, max(0, k-3))
            self.join(aux | {x, back_b})
            self.join(aux | {back_a, y})
            if split_low:
                assert (k, l) == (2, 1)
                cut = self.anchor - {min(self.anchor)}
                c = next(z for z in aux if self.colors[z] == 2)
                pair = {cut | {y, c}, cut | {back_a, y}}
                self.off.update(pair)
                self.forced.append(pair | {self.spoke(y), self.spoke(back_a)})
            self.keys.append(edge(x, y))
            for f in combinations(self.anchor | aux | {x, y}, r):
                if x not in f or y not in f:
                    self.mask.add(frozenset(f))
        self.base_n = len(self.colors)
        self.spokes = {self.spoke(x) for x in self.logical}
        for f in cliques(self.colors, self.edges, r):
            if f not in self.spokes and f not in self.off:
                self.block(f, self.high)
        for f in self.mask:
            self.block(f, (k-1, max(2, l))+(1,)*(p-2))
            if l > 1:
                self.block(f, (max(k, 3), l-1)+(1,)*(p-2))

    def point(self, c):
        self.colors.append(c)
        return len(self.colors)-1

    def join(self, f):
        self.edges.update(edge(u, v) for u, v in combinations(f, 2)
                          if self.colors[u] != self.colors[v])

    def spoke(self, v):
        return self.anchor | {v}

    def node(self, c, stable=False):
        x = self.point(c)
        self.join(self.spoke(x))
        if not stable:
            self.logical.add(x)
        return x

    def pad(self, v, c, t):
        assert t >= 0
        for _ in range(t):
            self.join([v, self.node(c, True)])

    def extra(self, v):
        for c in range(3, self.size):
            self.pad(v, c, 1)

    def block(self, f, profile):
        used = {self.colors[x] for x in f}
        self.join(f | {self.point(c) for c, n in enumerate(profile)
                       for _ in range(n-int(c in used))})


def neighbors(colors, graph):
    adj = [set() for _ in colors]
    for x, y in graph:
        assert colors[x] != colors[y]
        adj[x].add(y)
        adj[y].add(x)
    return adj


def cliques(colors, graph, r):
    adj = neighbors(colors, graph)

    def visit(a, pool):
        if len(a) == r:
            yield a
            return
        while pool:
            v = pool.pop()
            yield from visit(a | {v}, pool & adj[v])

    return set(visit(frozenset(), set(range(len(adj)))))


def layout(host, graph):
    r, p, c = host.r, host.p, host.colors
    objects = cliques(c, graph, r)
    req = {x: set(range(p))-{c[v] for v in x} for x in objects}
    depends = []
    for w in cliques(c, graph, r+1):
        group = {v: w-{v} for v in w}
        for v, x in group.items():
            depends.append((x, c[v], tuple(y for y in group.values() if y != x)))
    return objects, lambda t: peel(objects, req.get, depends, t)


def check_edit(host, graph, key):
    # One common vertex per remaining color. Both deletions must extend.
    a, b = key
    adj = neighbors(host.colors, graph)
    common = adj[a] & adj[b]
    assert len(common) == host.p-2 and all(common-{x} <= adj[x] for x in common)
    for x, y in ((a, b), (b, a)):
        assert any(host.colors[w] == host.colors[x] and w != x and common <= adj[w]
                   for w in adj[y])


def simulate(demands, links, switches, active):
    live = set(range(len(demands)))
    while True:
        new = {i for i in live if sum(a == i and b in live for a, b in links)
               + sum(x == i for x in switches[:active]) >= demands[i]}
        if new == live:
            return live
        live = new


def check(r, p, k, l, demands, links, switches):
    host = Graph(r, p, k, l, demands, links, switches, (k, l) == (2, 1))
    profiles = [(i, j)+(1,)*(p-2) for i, j in product(range(1, max(3, k)+2), range(1, max(2, l)+2))]
    profiles += [tuple(2 if j == i else 1 for j in range(p)) for i in range(2, p)]
    graph = host.edges.copy()
    for step in range(len(switches)+1):
        objects, calc = layout(host, graph)
        now = {t: calc(t) for t in profiles}
        expected = simulate(demands, links, switches, step)
        actual = {i for i, g in enumerate(host.gates) if host.spoke(g) in now[host.high]}
        assert actual == expected, (r, p, k, l, step, actual, expected)
        if step:
            for t in profiles:
                gain = (now[t] & old)-before[t]
                assert before[t] <= now[t]
                if t == host.high:
                    want = switches[step-1] in expected or (k, l) == (2, 1)
                    assert bool(gain) == want, (t, want, gain)
                    if (k, l) == (2, 1) and not expected:
                        assert gain == host.forced[step-1]
                elif (k, l) != (2, 1):
                    assert not gain, (host.high, t, gain)
            for x in objects-old:
                assert max(x) < host.base_n
        old, before = objects, now
        if step < len(switches):
            key = host.keys[step]
            check_edit(host, graph, key)
            graph.add(key)


def read_old(r, p, bit):
    # With a protected backup, the old y port reads the output.
    host = Graph(r, p, 2, 1, [2, int(not bit)], [(0, 1)], [0])
    key, = host.keys
    check_edit(host, host.edges, key)
    old, before = layout(host, host.edges)
    _, after = layout(host, host.edges | {key})
    change = (old & after(host.high))-before(host.high)
    assert change == (set() if bit else {host.spoke(host.outputs[0])})


def main():
    cases = 0
    for r, p in [(2, 4), (2, 5), (3, 5)]:
        for bit in [False, True]:
            read_old(r, p, bit)
            cases += 1
        for k, l in [(2, 1), (2, 2), (3, 1), (3, 2), (4, 3)]:
            # Gate 0 needs a switch and the output. Gate 1 needs two
            # distinct wires to gate 0, with one missing in negative tests.
            for bit in [False, True]:
                check(r, p, k, l, [2, 2], [(0, 1), (1, 0)]+[(1, 0)]*bit, [0])
                cases += 1
        print('PASS.', r, p, 'feedback, positive profiles, births and losses.')
    for k, l in [(2, 1), (2, 2), (3, 1)]:
        for bit in [False, True]:
            check(2, 4, k, l, [2, 2, 2], [(0, 1), (1, 2)]+[(2, 0)]*bit, [1, 2, 0])
            cases += 1
    print('PASS.', cases, 'physical graphs, including three-step controls.')


if __name__ == '__main__':
    main()
