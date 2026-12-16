"""Recompute coloured hypergraphs independently and test the online index and reductions."""
from collections import Counter
from itertools import product, combinations
from random import Random

from port_states import Rule
from star_quotas import Star, Global, peel, witnesses


stats = Counter()


def as_ports(s):
    a = [[0] * (len(s.a)+1) for _ in range(len(s.a)+1)]
    for i in s.colours:
        a[0][i+1], a[i+1][0] = s.a[i], s.b[i]
    return Rule.matrix(a)


def choices(g, y, x, mark):
    if mark:
        return [r for r in range(len(g.row)) if g.row[r] == g.row[y] | {x}]
    return [r for r in range(len(g.col)) if g.labels[r] == g.labels[x]
            and g.col[r] == g.col[x] | {y}]


def invariants(g):
    if g.half:
        h = g.half
        for x in h.dead:
            ready = {r for r in g.col[x] if g.ready(r)}
            assert len(ready) < h.p and h.near(x) == ready
            high = sum(h.score[r] >= len(ready) for r in ready)
            assert high == len(ready) or high >= g.s.global_cut+1
        for y, row in enumerate(g.row):
            assert len(h.links[y]) < h.p
            if g.ready(y) and row & h.dead:
                assert h.arg[y] in h.dead & row and h.score[y] <= len(h.near(h.arg[y]))
    elif len(g.s.heavy) == 1:
        for x, n in g.degree.items():
            assert n == sum(g.ready(r) for r in g.col[x])


def step(g, y, x, mark, peers):
    assert len(peers) >= g.s.global_cut
    before = g.leaves.copy(), g.live.copy()
    flag = g.insert(y, x, mark, peers[0] if peers else None)
    expected = peel(g.s, g.labels, len(g.row),
                    {(w, z) for w, row in enumerate(g.row) for z in row})
    assert flag == (before != expected)
    assert (g.leaves, g.live) == expected
    invariants(g)
    stats['positive' if flag else 'negative'] += 1


def compare(s, labels, n, e):
    g = Global(s, labels, n, e)
    for y, x in product(range(n), range(len(labels))):
        if (y, x) in e:
            continue
        for mark in (False, True):
            peers = choices(g, y, x, mark)
            if len(peers) >= s.global_cut:
                step(Global(s, labels, n, e), y, x, mark, peers)


def histories(rng, s):
    # Start with a repeated incidence pattern, perturb it, then take legal edits.
    n = 2*(s.member_cut+1)
    labels = list(s.colours) * n
    blueprint = [[rng.randrange(2) for _ in s.colours] for _ in range(2)]
    e = {(y, x) for y in range(n) for x, i in enumerate(labels)
         if blueprint[y % 2][i] and rng.random() < 0.93}
    g = Global(s, labels, n, e)
    for _ in range(25):
        options = []
        for y, row in enumerate(g.row):
            for x in range(len(labels)):
                if x not in row:
                    for mark in (True, False):
                        peers = choices(g, y, x, mark)
                        if len(peers) >= s.global_cut:
                            options.append((y, x, mark, peers))
        if not options:
            break
        step(g, *rng.choice(options))


def batches(p):
    s = Star([1, 1], [p, 1])
    t = s.global_cut
    # The last freshly ready centre becomes the next representative.
    labels = [0, 0, 0, 1]
    e = {(y, x) for y in range(t) for x in (0, 1, 3)}
    e.update((y, x) for y in range(t, p) for x in (0, 1))
    g = Global(s, labels, p, e)
    for y in range(t, p):
        peers = choices(g, y, 3, True)
        step(g, y, 3, True, peers[::-1])
    assert g.live == set(range(p))

    # A new point then a new batch join an existing group. A different
    # centre touching leaf 0 has a high score from outside the footprint.
    if p >= 9:
        labels = [0, 0, 0, 1]
        e = {(y, x) for y in range(t) for x in (0, 1, 3)}
        e.update({(t, 0), (t, 1), (t+1, 1), (t+1, 3),
                  (t+2, 0), (t+2, 1), (t+3, 0)})
        e.update((y, x) for y in range(t+3, t+3+p-1) for x in (2, 3))
        g = Global(s, labels, t+3+p-1, e)
        for y, x in [(t, 3), (t+1, 0), (t+2, 3)]:
            step(g, y, x, True, choices(g, y, x, True))
        assert not g.live
        assert g.half.near(0) == set(range(t+4))
        assert g.half.near(1) == set(range(t+3))


class Layout:
    """Permanent complete block, plus private centres and leaves."""
    def __init__(self, s):
        self.s = s
        self.labels, self.edges = [], set()
        self.n = s.B
        self.base = [[] for _ in s.colours]
        for i in s.colours:
            for _ in range(s.a[i]):
                self.base[i].append(self.leaf(i, s.B))

    def leaf(self, i, pad=0):
        x = len(self.labels)
        self.labels.append(i)
        self.edges.update((r, x) for r in range(pad))
        return x

    def row(self, *missing):
        y = self.n
        self.n += 1
        for i in self.s.colours:
            k = self.s.a[i] - missing.count(i)
            assert k >= 0
            self.edges.update((y, x) for x in self.base[i][:k])
        return y

    def connect(self, y, *xs):
        self.edges.update((y, x) for x in xs)

    def armed(self, i, j, mode):
        """A selectable centre needing one j cell. i is the switch colour."""
        s = self.s
        if mode == 'leaf':
            v = self.row(j, *([i]*s.a[i]))
            group = [self.leaf(i, s.b[i]) for _ in range(s.a[i])]
            self.connect(v, *group[1:])
            return v, (v, group[0], False, s.a[i]-1)
        v = self.row(j, i)
        x = self.leaf(i)
        self.connect(v, x)
        group = [self.row(i) for _ in range(s.b[i]-1)]
        for r in group[1:]:
            self.connect(r, x)
        return v, (group[0], x, True, s.b[i]-2)

    def edit(self, choice):
        y, x, mark, promised = choice
        self.edges.add((y, x))
        if mark:
            group = Counter(frozenset(v for r, v in self.edges if r == w) for w in range(self.n))
            assert group[frozenset(v for r, v in self.edges if r == y)] > promised
        else:
            group = Counter(frozenset(r for r, v in self.edges if v == w)
                            for w, c in enumerate(self.labels) if c == self.labels[x])
            assert group[frozenset(r for r, v in self.edges if v == x)] > promised

    def live(self):
        return peel(self.s, self.labels, self.n, self.edges)


def cell(s, i, j, mode, matrix, rows, cols):
    g = Layout(s)
    if mode == 'half':
        t = s.B//2-1
        def group():
            xs = [g.row(i, j) for _ in range(t+1)]
            u = g.leaf(i)
            for y in xs[1:]:
                g.connect(y, u)
            return xs, (xs[0], u, True, t)
        switches = [group() for _ in range(4)]
        pad = s.B - 2*(t+1)
    else:
        switches = []
        for _ in range(4):
            y, op = g.armed(i, j, mode)
            switches.append(([y], op))
        pad = s.b[j]-2
    for r, c in matrix:
        x = g.leaf(j, pad)
        for y in switches[r][0] + switches[c+2][0]:
            g.connect(y, x)
    old = g.live()
    for k in list(rows) + [z+2 for z in cols]:
        g.edit(switches[k][1])
    assert (old != g.live()) == any(r in rows and c in cols for r, c in matrix)
    stats[mode] += 1


def membership(s, matrix, rows):
    g = Layout(s)
    i = s.b.index(s.B) if s.B > s.A else s.a.index(s.A)
    j = (i+1) % len(s.a)
    columns = [g.leaf(j, s.b[j]-1) for _ in range(2)]
    switches = []
    for r in range(2):
        if s.B > s.A:
            x = g.leaf(i)
            group = [g.row(i) for _ in range(s.B)]
            for y in group[1:]:
                g.connect(y, x)
            switches.append((group[0], x, True, s.B-1))
        else:
            y = g.row(*([i]*s.A))
            group = [y]
            triggers = [g.leaf(i, s.b[i]) for _ in range(s.A)]
            g.connect(y, *triggers[1:])
            switches.append((y, triggers[0], False, s.A-1))
        for y in group:
            g.connect(y, *(columns[c] for c in range(2) if (r, c) in matrix))
    for k in rows:
        g.edit(switches[k])
    live, _ = g.live()
    assert {j for j, x in enumerate(columns) if x in live} == {c for r, c in matrix if r in rows}
    stats['member'] += 1


def subsets(xs):
    for n in range(len(xs)+1):
        yield from combinations(xs, n)


def enumerations(rng):
    for a, b in [([2, 1], [1, 1]), ([1, 2], [2, 1]), ([1, 1, 1], [3, 1, 1])]:
        s = Star(a, b)
        labels = list(s.colours)*2
        for _ in range(50):
            edges = {(y, x) for y in range(4) for x in range(len(labels))
                     if rng.random() < 0.68}
            all_new = list(witnesses(s, labels, 4, edges))
            assert len(all_new) == len(set(all_new))
            l, c = set(), set()
            for v, parts in all_new:
                if v is not None:
                    l.add(v)
                for y, leaves in parts:
                    c.add(y)
                    l.update(leaves)
            assert (l, c) == peel(s, labels, 4, edges)
            for e in edges:
                delta = list(witnesses(s, labels, 4, edges, e))
                old = set(witnesses(s, labels, 4, edges-{e}))
                assert len(delta) == len(set(delta))
                assert set(delta) == set(all_new) - old
                stats['deltas'] += 1


def feedback():
    # Replace a centre--leaf connection in a cycle by either an A-side
    # or a B-side control fork. The far end can be fixed false.
    for p in range(2, 6):
        for q in range(2, 5):
            for quota in range(1, 4):
                for mode in ('leaf', 'centre'):
                    if mode == 'leaf' and quota < 2 or mode == 'centre' and p < 3:
                        continue
                    for bit in (False, True):
                        s = Star([quota, 1], [p, q])
                        g = Layout(s)
                        # Main cycle R - H - S - J - R.
                        r = g.row(0, *([0] if mode == 'leaf' else []))
                        h = g.leaf(0, p-(3 if mode == 'centre' else 2))
                        nxt = g.row(0, 1)
                        j = g.leaf(1, q-2)
                        # Anchor R reads H and ignores incoming J by padding.
                        g.connect(r, h)
                        if bit:
                            g.connect(r, j)
                        g.connect(nxt, h, j)
                        y, op = g.armed(0, 1, mode)
                        second = g.leaf(1, q-2)
                        g.connect(y, second)
                        w = g.row(0, 1)
                        g.connect(w, second)
                        if mode == 'centre':
                            g.connect(w, h)
                        else:
                            v = g.leaf(0, p-2)
                            g.connect(w, v)
                            g.connect(r, v)
                        old = g.live()
                        assert r not in old[1]
                        g.edit(op)
                        new = g.live()
                        assert (new != old) == (r in new[1]) == bit
                        stats['forks'] += 1



def main():
    for n in range(2, 5):
        for v in product(range(1, 4), repeat=2*n):
            s = Star(v[:n], v[n:])
            assert s.kind == as_ports(s).classify()
            stats['tables'] += 1
    for a in product((1, 2), repeat=2):
        for b in product((1, 2), repeat=2):
            edges = list(product(range(3), repeat=2))
            for e in subsets(edges):
                compare(Star(a, b), (0, 0, 1), 3, set(e))
    feedback()
    enumerations(Random(5))
    rng = Random(42)
    for _ in range(300):
        n = rng.randrange(2, 5)
        s = Star([rng.randrange(1, 4) for _ in range(n)], [rng.randrange(1, 5) for _ in range(n)])
        histories(rng, s)
    for p in range(2, 12):
        batches(p)
    for matrix in subsets(list(product(range(2), repeat=2))):
        for rows in subsets([0, 1]):
            for a, b in [([1, 1], [1, 1]), ([3, 2], [1, 1]), ([2, 3], [4, 2]),
                         ([1, 1], [2, 2]), ([1, 2], [5, 1]), ([3, 2], [2, 4])]:
                membership(Star(a, b), matrix, rows)
            for cols in subsets([0, 1]):
                for p in range(2, 8):
                    cell(Star([1, 1], [p, 1]), 1, 0, 'half', matrix, rows, cols)
                for a, b in [([3, 1], [1, 2]), ([2, 3], [4, 2]), ([1, 2], [2, 2])]:
                    cell(Star(a, b), 0, 1, 'leaf', matrix, rows, cols)
                for p in (2, 3, 6):
                    cell(Star([2, 1], [p, 2]), 0, 1, 'centre', matrix, rows, cols)
    print('PASS. Star quotas and legal histories', dict(stats))


if __name__ == '__main__':
    main()
