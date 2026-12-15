"""Reconstruct unit vertex peeling from actual records, with one switch."""
from itertools import product

from check_face_branch import subsets
from check_face_shadow import cliques
from check_part_gap import Host, test_table


class Vertex(Host):
    def __init__(self, e, h, p, bit):
        self.e, self.r, self.h, self.p = e, 1, h, p
        self.colors, self.records, self.signals, self.pending = [], set(), set(), set()
        self.all = set(range(p))
        o, a, b, d = range(4)
        gates = [self.point(o), self.point(o)]
        self.root = gates[0]
        t = self.point(o)
        extra = set(range(4, h+2))

        def request(*colors):
            return frozenset(extra | set(colors))

        def signal(v, *pairs):
            self.signal(frozenset([v]), pairs)

        def witness(*vertices):
            self.logic(frozenset(vertices) | self.fresh(extra))

        if h == 1:
            key = request(a)
            signal(t, key, request(b))
        else:
            key = request(a, b)
            signal(t, key, request(a, d))
        switch = self.fresh(key) | {t}
        self.key = frozenset(sorted(switch)[:e])
        assert t in self.key
        self.plant(switch)
        for v in self.key:
            self.plant(switch-{v} | {self.point(self.colors[v])})
        for v in switch-{t}:
            self.box({v}, 1)
        for v in gates:
            signal(v, key)
        for i in range(1+int(bit)):
            ends = [t if i == 0 else gates[0], gates[1-i]]
            if h == 1:
                rule = self.point(a)
                signal(rule, request(b), request(d))
                witness(gates[i], rule)
                for color, end in zip([b, d], ends):
                    wire = self.point(color)
                    signal(wire, request(a), request(o))
                    witness(rule, wire)
                    witness(wire, end)
            else:
                arms = [self.point(a), self.point(b)]
                witness(gates[i], *arms)
                for c, z, v, end in zip([a, b], [b, a], arms, ends):
                    y, w = self.point(z), self.point(c)
                    signal(v, request(o, z), request(z, d))
                    signal(y, request(c, d), request(c, o))
                    signal(w, request(z, o), request(o, d))
                    witness(v, y, self.point(d))
                    witness(y, w, self.point(o))
                    witness(w, end, self.point(d))
        for face in self.pending-self.signals:
            self.box(face, 1)
        self.records.remove(self.key)
        before = cliques(self.records, e, p)
        after = cliques(self.records | {self.key}, e, p)
        for j in range(e, p+1):
            assert after[j]-before[j] == {x for x in subsets(switch, j) if self.key <= x}
        for v in self.key:
            assert any(switch-{v} < y for y in before[h+1])
        for graph, expect in [(before, False), (after, bit)]:
            table = test_table(self.colors, p, 1, h+1, graph[h+1])
            assert (frozenset([t]) in table({})) == expect
            assert (frozenset([self.root]) in table({})) == expect
            assert bool(self.signals & table({})) == expect
            for k in subsets(range(p), h):
                assert not self.signals & table({k: 2})


def three():
    # Acyclic arcs, then a single closing arc, with the middle edge optional.
    for bits in product([False, True], repeat=5):
        colors = [0]*4
        records = set()
        for (u, v), enabled in zip([(0, 1), (0, 2), (1, 3), (2, 3), (3, 0)], bits):
            path = [u]+list(range(len(colors), len(colors)+5))+[v]
            colors.extend([1, 2, 0, 1, 2])
            for i in range(6):
                if i != 2 or enabled:
                    records.add(frozenset(path[i:i+2]))
        assert not cliques(records, 2, 3)[3]
        table = test_table(colors, 3, 1, 2, records)
        expect = bits[4] and ((bits[0] and bits[2]) or (bits[1] and bits[3]))
        assert (frozenset([0]) in table({})) == bool(table({})) == expect
        assert all(not table({frozenset([k]): 2}) for k in range(3))


if __name__ == '__main__':
    three()
    for case in [(2, 1, 4), (2, 1, 5), (2, 2, 4), (3, 2, 4), (3, 3, 5), (4, 3, 5)]:
        for bit in [False, True]:
            Vertex(*case, bit)
    print('PASS. 32 cyclic orientations and 12 vertex hosts with one to three added colors.')
