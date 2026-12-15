"""Check the physical profile encodings by peeling, with direct truth-table oracles."""
from itertools import combinations, product
from check_parts import core, edge


class Net:
    """Each pin (shore, key) is a singleton on the opposite shore."""

    def __init__(self, k, q, keys):
        self.k = k
        self.q = q
        self.keys = keys
        self.caps = [q]*(2*k) + [1]*(2*keys)
        self.colors = []
        self.shore = []
        self.edges = set()
        self.anchor = {}
        self.demands = {}
        for side in range(2):
            for c, cap in enumerate(self.caps):
                self.anchor[side, c] = [self.point(side, c) for _ in range(cap)]
        for i, j in product(*[[i for i, s in enumerate(self.shore) if s == side]
                              for side in range(2)]):
            if self.colors[i] != self.colors[j]:
                self.edges.add(edge(i, j))

    def point(self, side, color):
        self.colors.append(color)
        self.shore.append(side)
        return len(self.colors)-1

    def pin(self, side, key):
        return 2*self.k + self.keys*side + key

    def gate(self, side, key, limits=None, need=()):
        c = self.pin(side, key)
        g = self.point(side, c)
        self.demands[g] = {self.pin(1-side, k) for k in need}
        for d in range(len(self.caps)):
            if d != c and d not in self.demands[g]:
                bound = (limits or {}).get(d, self.caps[d])
                for x in self.anchor[1-side, d][:bound]:
                    self.edges.add(edge(x, g))
        return g

    def wire(self, g, h):
        assert self.shore[g] != self.shore[h]
        assert self.colors[h] in self.demands[g]
        assert self.colors[g] not in self.demands[h]
        self.edges.add(edge(g, h))

    def check(self, root, switch, accept, full=True):
        xy = edge(root, switch)
        assert xy not in self.edges
        new = self.edges | {xy}
        assert all(self.shore[x] != self.shore[y] and self.colors[x] != self.colors[y]
                   for x, y in new)
        for c, bound in enumerate(self.caps):
            t = [1]*len(self.caps)
            t[c] = bound+1
            assert not core(self.colors, new, t)
        count = 0
        for values in product(range(self.q), repeat=self.k):
            if accept(values):
                count += 1
        found = 0
        pre_values, post_values = set(), set()
        for digits in product(range(1, self.q+1), repeat=2*self.k):
            t = digits + (1,)*(2*self.keys)
            old = core(self.colors, self.edges, t)
            post = core(self.colors, new, t)
            exact = all(a+b == self.q+1 for a, b in zip(digits[::2], digits[1::2]))
            expected = exact and accept(tuple(a-1 for a in digits[::2]))
            assert old <= post and post-old == ({root} if expected else set()), (t, post-old)
            if full:
                assert (root in post) == all(
                    a+b <= self.q+1 for a, b in zip(digits[::2], digits[1::2]))
            found += int(expected)
            if root in old:
                pre_values.add(digits)
            if root in post:
                post_values.add(digits)
        assert found == count
        if full and self.q == 2:
            def frontier(items):
                return {t for t in items if not any(
                    s != t and all(x <= y for x, y in zip(t, s)) for s in items)}

            old_top, new_top = frontier(pre_values), frontier(post_values)
            assert new_top-old_top == post_values-pre_values
            solutions = [x for x in product((0, 1), repeat=self.k) if accept(x)]
            faces = {tuple(z for a, b in zip(f, g) for z in
                           ((a+1, 2-a) if a == b else (1, 1)))
                     for f, g in combinations(solutions, 2)
                     if sum(a != b for a, b in zip(f, g)) == 1}
            assert old_top-new_top == faces


def box_graph(k, q, boxes):
    graph = Net(k, q, k+1)
    root = graph.gate(0, 0, need=range(k+1))
    switch = graph.gate(1, 0)
    for i in range(k):
        for a in range(q):
            graph.wire(root, graph.gate(1, i+1, {2*i: a+1, 2*i+1: q-a}))
            if a+1 < q:
                graph.wire(root, graph.gate(1, 0, {2*i: a+1, 2*i+1: q-1-a}))
    for box in boxes:
        graph.wire(root, graph.gate(1, 0, box))
    return graph, root, switch


def formulas():
    literals = list(product(range(2), range(2)))
    clauses = [set(c) for n in range(5) for c in combinations(literals, n)]
    for formula in product(clauses, repeat=2):
        boxes = [{2*i+(1-b): 1 for i, b in clause} for clause in formula]
        g, x, y = box_graph(2, 2, boxes)
        g.check(x, y, lambda f: all(any(f[i] == b for i, b in c) for c in formula))


def clique_cases():
    for bits in product(range(2), repeat=3):
        edges = {p for p, on in zip(combinations(range(3), 2), bits) if on}

        def accept(f):
            return all(pair in edges for pair in combinations(f, 2))
        # Enforce strictly increasing order to count each unlabelled choice once.
        boxes = [{2*i: a+1, 2*i+1: 3-a, 2*j: b+1, 2*j+1: 3-b}
                 for i, j in combinations(range(3), 2)
                 for a, b in product(range(3), repeat=2) if (a, b) not in edges]
        g, x, y = box_graph(3, 3, boxes)
        g.check(x, y, accept)


def layered():
    # Arbitrary acceptance predicate on two ternary choices. Build an OR of
    # accepted pairs, using two copies of every gate with four rotating phases.
    g = Net(2, 3, 4)

    def gate(d, op, args=(), limits=None):
        base = 2*((d//2) % 2)
        prev = 2*(((d-1)//2) % 2)
        pins = {'and': (prev, prev+1), 'or': (prev,), 'test': ()}[op]
        pair = [g.gate(d % 2, base+j, limits, pins) for j in (0, 1)]
        for r in pair:
            for i, child in enumerate(args):
                g.wire(r, child[i if op == 'and' else 0])
        return pair

    def accept(f):
        return (f[0] + 2*f[1]) % 3 == 1
    value = {(i, a): gate(0, 'test', limits={2*i: a+1, 2*i+1: 3-a})
             for i, a in product(range(2), range(3))}
    slack = [gate(0, 'test', limits={2*i: a+1, 2*i+1: 2-a})
             for i, a in product(range(2), repeat=2)]
    pairs = [gate(1, 'and', [value[0, a], value[1, b]])
             for a, b in product(range(3), repeat=2) if accept((a, b))]
    ok, bad = gate(2, 'or', pairs), gate(2, 'or', [gate(1, 'or', slack)])
    for d in range(3, 7):
        ok, bad = gate(d, 'or', [ok]), gate(d, 'or', [bad])
    x = g.gate(1, 2, need=(2, 3))
    g.wire(x, ok[0])
    g.wire(x, bad[1])
    y = g.gate(0, 3)
    g.check(x, y, accept, full=False)


def check_spokes():
    """Single marked edge with a three-group inner block, plain outer blocks."""
    from check_parts import truss
    g, x, y = box_graph(1, 2, [{0: 1}])
    xy = edge(x, y)
    colors = g.colors.copy()
    hub = len(colors)
    colors.append(len(g.caps))
    p = len(g.caps) + 1
    spokes = {edge(hub, i) for i in range(hub)}

    def block(a, b, groups):
        slots = []
        for group, c, i in product(range(groups), range(p), range(2)):
            if (group, c, i) == (0, colors[a], 0):
                point = a
            elif (group, c, i) == (int(groups != 1), colors[b], 0):
                point = b
            else:
                point = len(colors)
                colors.append(c)
            slots.append((point, group))
        return {edge(u, v) for (u, l), (v, r) in combinations(slots, 2)
                if colors[u] != colors[v] and (groups == 1 or l != r)} - {edge(a, b)}

    fixed = g.edges | block(x, y, 3)
    old = fixed | spokes
    for a, b in fixed:
        old.update(block(a, b, 1))
    assert xy not in old
    common = {z for z in range(len(colors)) if edge(x, z) in old and edge(y, z) in old}
    assert len(common) == 1+2*(p-2)
    assert all(edge(u, v) not in old for u, v in combinations(common, 2))
    for z, i in product(common, (x, y)):
        assert any(edge(u, z) in old and edge(u, i) in old for u in range(len(colors)))
    before, after = truss(colors, old), truss(colors, old | {xy})
    for a, b in product((1, 2), repeat=2):
        t = (a, b) + (1,)*(p-3) + (2,)
        pre, post = before(t), after(t)
        assert pre <= post
        expected = {edge(hub, x)} if (a, b) == (2, 1) else set()
        assert (post - pre) - {xy} == expected
        assert old - spokes <= pre and xy in post
    for c in range(p):
        t = [1]*p
        t[c] = 3
        assert not after(t)


if __name__ == '__main__':
    formulas()
    clique_cases()
    layered()
    check_spokes()
    print('PASS. 256 formulas, 8 ordered clique encodings, 1 layered circuit, 1 three-group truss host.')
