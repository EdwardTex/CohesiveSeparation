"""A physical three-hub host for bounded clauses and shared input bits."""
from collections import Counter, defaultdict
from itertools import permutations

from check_caps import labels, triangle_motifs
from check_keyed import compile_system, greatest
from check_one_birth import edge, simulate
from check_parts import peel


class Host:
    def __init__(self, clauses, ports=()):
        # Clause lists of size zero are false. Treat such a gate as permanently off.
        self.n = len(clauses)
        self.off = {g for g, tests in enumerate(clauses) if [] in tests}
        contacts = []
        self.owners = list(range(self.n))
        for g, tests in enumerate(clauses):
            for options in tests:
                if not options:
                    continue
                assert len(options) <= 2
                if len(options) == 1:
                    j, = options
                    contacts.append([(g, 1), (j, 1), (j, -1)])
                    continue
                # A helper has a separate ring of rows. It can participate
                # only with its own supplier, even if the requester is absent.
                group = [(g, 1)]
                for j in options:
                    h = len(self.owners)
                    self.owners.append(h)
                    group.append((h, -1))
                    contacts.append([(h, 1), (j, 1), (j, -1)])
                contacts.append(group)

        # Each reserved port owns one slot-2 column. External support
        # for its two hub spokes is supplied by the caller.
        contacts.extend([(g, 1)] for g in ports)
        total = Counter(x for group in contacts for x in group)
        self.rows, self.columns, self.arcs = {}, {}, set()
        self.switch, self.probe = [], []
        self.owner = {}
        self.next_id = 3
        stock = defaultdict(list)
        for g in self.owners:
            a, b = total[g, 1], total[g, -1]
            size = max(a, b)+abs(a-b)+2
            ring = []
            for _ in range(size):
                for sign in [1, -1]:
                    r = self.new()
                    ring.append(r)
                    stock[g, sign].append(r)
                    self.rows[r], self.owner[r] = sign, g
                    for z in range(3):
                        self.arc(z, r, sign)
            self.switch.append(edge(2, ring[0]))
            self.probe.append(edge(0, ring[1]))
            for i, r in enumerate(ring):
                # Missing hub is 0 or 1 on ties. The switch touches just these ties.
                self.column(i % 2, [r, ring[(i+1) % len(ring)]])
        for group in contacts:
            self.column(2, [stock[key].pop() for key in group])
        for g in self.owners:
            left, right = stock[g, 1], stock[g, -1]
            if len(left) < len(right):
                left, right = right, left
            while len(left) > len(right):
                self.column(2, [left.pop(), left.pop(), right.pop()])
            while left:
                self.column(2, [left.pop(), right.pop()])
        self.ports = {self.owner[rs[0]]: b for b, (_, rs) in self.columns.items()
                      if len(rs) == 1}
        self.edges = {edge(x, y) for x, y in self.arcs}
        assert len(self.edges) == len(self.arcs)
        self.prepared = set(self.edges)
        self.oriented = set(self.arcs)
        # Give every permanent arc a private triangle of each type.
        for u, v in self.arcs:
            if edge(u, v) in self.switch[:self.n]:
                continue
            x, y = self.new(), self.new()
            self.oriented.update([(v, x), (x, u), (u, y), (y, v)])
            self.prepared.update([edge(v, x), edge(x, u), edge(u, y), edge(y, v)])

    def new(self):
        k = self.next_id
        self.next_id += 1
        return k

    def arc(self, x, y, sign):
        self.arcs.add((x, y) if sign == 1 else (y, x))

    def column(self, slot, group):
        assert len(set(group)) == len(group) and 1 <= len(group) <= 3
        assert len(group) == 1 or {self.rows[r] for r in group} == {-1, 1}
        b = self.new()
        self.columns[b] = (slot, group)
        self.arc(b, (slot+1) % 3, 1)
        self.arc(b, (slot+2) % 3, -1)
        for r in group:
            self.arc(r, b, self.rows[r])


def profiles(edges, oriented, tests=None):
    motifs = [[], []]
    for triangle in triangle_motifs(edges):
        out = set()
        for x, y in triangle:
            assert ((x, y) in oriented) != ((y, x) in oriented)
            out.add(x if (x, y) in oriented else y)
        motifs[int(len(out) != 3)].append(triangle)
    rules = [(e, j, t-{e}) for j, group in enumerate(motifs) for t in group for e in t]
    tests = tests or [(1, 0), (0, 1), (1, 1), (2, 0), (0, 2)]
    return {t: peel(edges, lambda _: [0, 1], rules, t) for t in tests}, motifs


def edge_delta(before, after, key):
    common = [t for t in after if key in t]
    assert len(after) == len(before)+len(common)
    seen = set().union(*before)
    assert all(t-{key} <= seen for t in common)
    return len(common)


def clauses(d, links, switches):
    out = [[] for _ in d]
    for g, h in links:
        out[g].append(h)
    result = []
    for i, t in enumerate(d):
        if i in switches:
            assert t == 2 and len(out[i]) == 1
            result.append([out[i]])
        elif t == 1:
            result.append([out[i]])
        else:
            assert t == len(out[i]) == 2
            result.append([[j] for j in out[i]])
    for tests in result:
        for options in tests:
            while len(options) > 2:
                branch = [options.pop(), options.pop()]
                options.append(len(result))
                result.append([branch])
    return result


def check(program):
    d, links, switches = program
    host = Host(clauses(*program))
    states = {}
    for order in permutations(switches):
        old = None
        for j in range(len(order)+1):
            on = frozenset(order[:j])
            if on not in states:
                active = simulate(d, links, order, j)
                missing = {host.switch[g] for g in (set(switches)-on) | host.off}
                edges = host.edges-missing
                triangles = list(triangle_motifs(edges))
                assert all(len(set().union(*t) & {0, 1, 2}) == 1 for t in triangles)
                assert max(Counter(e for t in triangles for e in t).values()) <= 3
                assert set(labels(set().union(*edges), [set(e) for e in edges]).values()) == {4}
                truss = labels(edges, triangles)
                assert set(truss.values()) <= {1, 2}
                assert {g for g in range(len(d)) if truss[host.probe[g]] == 2} == active
                assert bool(active) == (2 in truss.values())
                dig = host.prepared-missing
                table, (cycle, flow) = profiles(dig, host.oriented)
                assert table[1, 0] == set().union(*cycle)
                assert table[0, 1] == set().union(*flow)
                assert table[1, 0] & table[0, 1] == edges
                assert not table[2, 0] and not table[0, 2]
                assert table[1, 1] <= {e for e in edges if truss[e] == 2}
                assert {g for g in range(len(d)) if host.probe[g] in table[1, 1]} == active
                states[on] = edges, triangles, flow
            edges, triangles, flow = states[on]
            if old:
                prev, plain, trans = old
                key = host.switch[order[j-1]]
                assert edges-prev == {key}
                assert edge_delta(plain, triangles, key) == 2
                assert edge_delta(trans, flow, key) == 1
            old = states[on]
    return len(states)


if __name__ == '__main__':
    # A cyclic two-way dependency with OR, AND and repeated keys.
    system = [
        [(2, [[({0}, set()), ({1}, set())], [(set(), {1})]])],
        [(1, [[(set(), {0})]])],
    ]
    assert greatest(system, set()) == set() and greatest(system, {0}) == {0, 1}
    a, b, c, _ = compile_system(system, 0, 2)
    count = check((a, b, c))
    count += check(([2, 1, 2, 2], [(0, 1), (1, 2), (1, 3), (2, 0), (3, 0)], [0, 2, 3]))
    print('PASS.', count, 'snapshots, support, polarity, all thresholds and birth counts.')
