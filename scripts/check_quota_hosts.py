"""Recover witnesses from records, including shared-demand feedback and quota filters."""
from itertools import product

from check_face_branch import subsets
from check_face_shadow import cliques
from check_part_gap import Host, tags, test_table
from check_quota_cone import cone, layers, realizable


class Site(Host):
    def __init__(self, e, r, h, p):
        self.e, self.r, self.h, self.p = e, r, h, p
        self.all = set(range(p))
        self.colors, self.records = [], set()

    def row(self, face):
        by_color = {self.colors[v]: v for v in face}
        return by_color

    def supply(self, face, sizes):
        old = self.row(face)
        groups = []
        for i, size in enumerate(sizes):
            part = [old[i]] if i in old else []
            part += [self.point(i) for _ in range(size-len(part))]
            groups.append(part)
        for f in product(*groups):
            self.plant(frozenset(f))

    def full_switch(self, f, key):
        self.plant(f)
        for v in key:
            self.plant(f-{v} | {self.point(self.colors[v])})

    def table(self, on):
        top = cliques(on, self.e, self.r+self.h)[self.r+self.h]
        return test_table(self.colors, self.p, self.r, self.r+self.h, top)


def vertex(t, reverse, bit):
    def edge(u, v):
        return frozenset([u, v])

    # O=0, A=1, B=2. The edited edge can attach at either A or B.
    g = Site(2, 1, 1, 3)
    signals = set()

    def node(i, *reserved):
        v = g.point(i)
        signals.add(frozenset([v]))
        for j in g.all-{i}:
            assert reserved.count(j) <= t[j]
            for _ in range(t[j]-reserved.count(j)):
                w = g.point(j)
                g.records.add(edge(v, w))
                g.supply({w}, t)
        return v

    gates = [node(0, 1), node(0, 1)]
    port = node(0, 1, 2)
    end = g.point(2 if reverse else 1)
    g.supply({end}, t)
    for i in range(1+int(bit)):
        rule = node(1, 2, 2)
        g.records.add(edge(gates[i], rule))
        for j in range(2):
            path = [rule, node(2, 0, 1)]
            if i == j == 0:
                if reverse:
                    path += [node(0, 2, 2), node(2, 0, 1), node(1, 0, 2)]
                path.append(port)
            else:
                path.append(gates[1-i])
            g.records.update(edge(x, y) for x, y in zip(path, path[1:]))
    key = edge(port, end)
    assert not any(key <= f for f in cliques(g.records | {key}, 2, 3)[3])
    profile = {frozenset([i]): k for i, k in enumerate(t)}
    before, after = [g.table(rows)(profile) for rows in [g.records, g.records | {key}]]
    assert not signals & before
    assert (frozenset([gates[0]]) in after) == bool(after-before) == bit


def one_birth(e, h):
    g = Site(e, e, h, e+h+1)
    f = g.fresh(g.all)
    key = frozenset(range(e))
    g.full_switch(f, key)
    before, after = g.table(g.records-{key}), g.table(g.records)
    requests = [j for j in subsets(g.all, h) if j & key]
    ports = {x for w in subsets(f, e+h) if key <= w
             for x in subsets(w, e) if not key <= x}
    count = 0
    for pair in subsets(requests, 2):
        common = key.intersection(*pair)
        for d in range(2, e+3):
            t = dict.fromkeys(pair, d)
            assert (ports <= after(t)) == (d <= 1+len(common))
            assert (ports <= before(t)) == (common == key and d <= e)
            count += 1
    return count


class Shared(Site):
    """The edit and the return wire both pay the same quota of four."""
    def __init__(self, bit):
        super().__init__(2, 2, 2, 5)
        self.palette = set(range(4))
        self.extra = frozenset([4])
        self.pending, self.signals = set(), set()
        self.need = frozenset([3, 4])
        f = self.fresh(self.all)
        self.trigger = frozenset([1, 2])
        self.key = self.need
        self.full_switch(f, self.key)
        gate = [self.fresh([0, 1]) for _ in range(2)]
        self.signal(self.trigger, [self.need])
        for g in gate:
            self.signal(g, [self.extra | {2}])
        for i in range(1+int(bit)):
            z = self.point(2)
            self.logic(gate[i] | {z} | self.fresh(self.extra))
            for c in [0, 1]:
                arm = gate[i]-{self.row(gate[i])[c]} | {z}
                if not i and not c:
                    self.wire(arm, (c, 3), self.trigger, (3, 0))
                else:
                    self.wire(arm, (c, 3), gate[1-i], (3, 2))
        for face in (self.pending | set(subsets(f, 2)))-self.signals-{self.key}:
            self.supply(face, [1, 1, 1, 2, 2])
        old = cliques(self.records-{self.key}, 2, 5)
        new = cliques(self.records, 2, 5)
        assert new[5]-old[5] == {f}
        for j in range(2, 6):
            assert new[j]-old[j] == {w for w in subsets(f, j) if self.key <= w}
        t = {self.need: 4}
        a, b = [test_table(self.colors, 5, 2, 4, graph[4])(t) for graph in [old, new]]
        assert not self.signals & a
        assert (self.trigger in b) == (gate[0] in b) == bool(b-a-{self.key}) == bit

    def signal(self, face, reserved):
        super().signal(face, reserved)
        if face != self.trigger and self.need <= self.all-tags(self.colors, face):
            for _ in range(3):
                self.logic(face | self.fresh(self.need))


class Filter(Site):
    """An arbitrary threshold vector on one attachment, including nonproduct quotas."""
    def __init__(self, e, h):
        super().__init__(e, 2, h, h+3)
        self.groups = list(subsets(self.all, h))
        self.t = {j: 1+(i % 2) for i, j in enumerate(self.groups)}
        self.root = self.fresh([0, 1])
        self.first = []
        for j in subsets(self.all-{0, 1}, h):
            for _ in range(self.t[j]):
                self.chain(j)
        peel = self.table(self.records)
        assert self.root in peel(self.t)
        for j in self.groups:
            raised = dict(self.t)
            raised[j] += 1
            alive = peel(raised, {self.root})
            assert not any(all(x in alive for x in subsets(w, 2)) for w in self.first), j

    def chain(self, outgoing):
        x = self.root
        for index, test in enumerate(self.groups):
            w = x | self.fresh(outgoing)
            self.plant(w)
            if not index:
                self.first.append(w)
            others = [y for y in subsets(w, 2) if y != x]
            check = others.pop()
            sizes = [2 if k not in test else 1 for k in range(self.p)]
            sizes[min(test)] = self.t[test]
            self.supply(check, sizes)
            if index+1 < len(self.groups):
                x = others.pop()
                incoming = tags(self.colors, w-x)
                outgoing = next(j for j in subsets(self.all-tags(self.colors, x), self.h)
                                if j != incoming)
                for j in subsets(self.all-tags(self.colors, x), self.h):
                    for _ in range(self.t[j]-int(j in (incoming, outgoing))):
                        f = x | self.fresh(j)
                        self.plant(f)
                        others.extend(y for y in subsets(f, 2) if y != x)
            for y in others:
                self.box(y, 2)


def jump(h, d, mode):
    """One expensive exterior group. Its complement consists of A,B."""
    q = h+2
    e = 3 if mode == 'triple' else 2
    colors, rows = [], []

    def add(i):
        colors.append(i)
        return len(colors)-1

    group = frozenset(range(h))
    a, b = add(h), add(h+1)
    copies = [[add(j) for j in range(h)] for _ in range(d)]
    if mode == 'ordinary' and h < 3:
        x, y = add(h), add(h+1)
        for i, j, count in [(a, b, 1), (x, y, 1), (x, b, d-1), (a, y, d-1)]:
            for _ in range(count):
                rows.append(frozenset([i, j]+[add(k) for k in range(h)]))
    else:
        rows = [frozenset([a, b]+c) for c in copies]
        if h == 1:
            rows.pop()
            rows.extend(frozenset([v]+copies[-1]) for v in [a, b])
        elif h == 2:
            rows.append(frozenset([b, copies[0][0], copies[1][1]]))
        else:
            rows.append(frozenset([a, b, copies[0][0]]+copies[1][1:-1]))
    f = layers(rows, q)
    used = {v for x in rows for v in x}
    if mode == 'directed' and h <= 2:
        u, v, w = (a, b, copies[-1][0]) if h == 1 else (a, copies[0][0], copies[1][1])
        order = [i for i in sorted(used) if i not in (u, v, w)]+[v, u, w]
        arcs = {(i, j) for i, j in product(used, repeat=2)
                if {i, j} in f[2] and order.index(i) < order.index(j)}
        arcs.remove((v, w))
        arcs.add((w, v))
        for x in subsets(used, 3):
            assert (x in f[3]) == (all(y in f[2] for y in subsets(x, 2)) and
                                   not all(any((i, j) in arcs for j in x) for i in x))
    assert realizable(f, colors, 3 if mode == 'directed' else e)
    viable, bad = cone(rows, colors, e, 1, h, q, {group: d})
    assert viable and bad
    assert len(rows) == (2*d if mode == 'ordinary' and h <= 2 else d+1)


if __name__ == '__main__':
    for t, reverse, bit in product([(1, 1, 2), (2, 3, 2), (3, 1, 4)], [True, False], [True, False]):
        vertex(t, reverse, bit)
    print('PASS. 12 three-part vertex reductions including both edit colors.')
    n = sum(one_birth(e, h) for e, h in [(2, 1), (2, 2), (3, 2), (3, 3)])
    print(f'PASS. {n} one-birth profiles with two elevated demands.')
    for bit in [False, True]:
        Shared(bit)
    for h, d, mode in product(range(1, 5), range(2, 5), ['ordinary', 'directed', 'triple']):
        jump(h, d, mode)
    print('PASS. Shared-request switches and 36 links across three input classes.')
    for e, h in [(2, 1), (2, 2), (3, 2)]:
        Filter(e, h)
    print('PASS. Three quota filters, each tested with a pinned root and all single increases.')
