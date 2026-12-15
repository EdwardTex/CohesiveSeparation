"""From e-records to all missing-color requests, with moving r-face wires."""
from collections import deque
from itertools import combinations, product

from check_face_branch import subsets, peel as scalar
from check_face_shadow import cliques


def tags(colors, x):
    return frozenset(colors[v] for v in x)


def test_table(colors, p, i, j, witnesses):
    keys = {t: n for n, t in enumerate(subsets(range(p), j-i))}
    queries, incident, rules = {}, {}, []
    for w in witnesses:
        parts = tags(colors, w)
        assert len(parts) == j
        rule = []
        for x in subsets(w, i):
            if x not in queries:
                missing = set(range(p))-tags(colors, x)
                queries[x] = [keys[k] for k in subsets(missing, j-i)]
                incident[x] = []
            incident[x].append(len(rules))
            rule.append((x, keys[parts-tags(colors, x)]))
        rules.append(rule)

    def peel(t, pinned=frozenset()):
        levels = [t.get(k, 1) for k in keys]
        counts = {x: [0]*len(keys) for x in queries}
        for rule in rules:
            for x, key in rule:
                counts[x][key] += 1
        todo = [x for x, req in queries.items() if x not in pinned and any(counts[x][k] < levels[k] for k in req)]
        alive = set(queries)
        removed = set()
        while todo:
            x = todo.pop()
            if x not in alive:
                continue
            alive.remove(x)
            for z in incident[x]:
                if z in removed:
                    continue
                removed.add(z)
                for y, k in rules[z]:
                    counts[y][k] -= 1
                    if y not in pinned and counts[y][k] == levels[k]-1:
                        todo.append(y)
        return alive

    return peel


def transitions(palette, start, end):
    """State (incoming, outgoing) becomes (dropped, incoming)."""
    todo = deque([(start, [])])
    seen = {start}
    while todo:
        (a, b), path = todo.popleft()
        if (a, b) == end:
            return path
        for c in palette-{a, b}:
            if (c, a) not in seen:
                seen.add((c, a))
                todo.append(((c, a), path+[c]))
    raise AssertionError('unreachable terminal')


class Host:
    def __init__(self, e, r, h, p, bit, width=1, no_full=False):
        assert 2 <= e <= r+h and r >= 2 and h > 0 and r+h < p
        self.e, self.r, self.h, self.p = e, r, h, p
        self.colors, self.records, self.signals = [], set(), set()
        self.all = set(range(p))
        self.palette = set(range(r+2))
        self.extra = frozenset(range(r+2, r+h+1))
        # A=0, B=1, C=2, D=3. The switch lacks A,D in the routing palette.
        if e > r:
            assert not no_full
            self.trigger = self.fresh(self.palette-{0, 3})
            x = self.point(0)
            short = self.trigger | {x} | self.fresh(self.extra)
            endpoint = self.key = frozenset({x} | set(sorted(short-{x})[:e-1]))
            self.born = {short}
        else:
            endpoint = self.fresh({0, 1} | set(range(4, 4+e-2)))
            self.key = endpoint
            x, = [v for v in endpoint if self.colors[v] == 0]
            core = self.fresh(self.palette-{0, 3}-tags(self.colors, endpoint))
            self.trigger = endpoint-{x} | core
            assert len(self.trigger) == r
            short = endpoint | core | self.fresh(self.extra)
            if no_full:
                # Rank a=0 uses h+1 disjoint branches. Rank a=1 uses a
                # two-state cycle for q=3,4,5. Choose a port missing a request.
                q = p-e
                if e == r:
                    self.born = {short}
                    ext = sorted(self.all-tags(self.colors, endpoint))
                    assert q == h+1
                    for i in set(ext)-{3}:
                        self.born.add(endpoint | self.fresh(set(ext)-{i}))
                else:
                    assert r == e+1 and q == h+2 and q in (3, 4, 5)
                    cols = sorted(tags(self.colors, core))+sorted(self.extra)+[3]
                    points = [[self.point(i) for _ in range(2)] for i in cols]
                    # Choose a port containing colors 2 and the first other color
                    # out of a branch missing 3. We need an exterior h-set for
                    # this arm, with no extension by h vertices.
                    core = frozenset([points[0][0], points[1][0]])
                    self.trigger = endpoint-{x} | core
                    self.born = set()
                    for k in range(q):
                        for b in (0, 1):
                            self.born.add(endpoint | {points[i][b ^ int(i > k)]
                                                      for i in range(q) if i != k})
                assert 3 not in tags(self.colors, self.trigger)
            else:
                self.born = {short}
                for v in core:
                    part = short-{v}
                    self.born.add(part | self.fresh(self.all-tags(self.colors, part)))
        for f in self.born:
            self.plant(f)
            for v in endpoint:
                self.plant(f-{v} | {self.point(self.colors[v])})
        self.protected = set()
        self.pending = set()
        for f in self.born:
            for face in subsets(f, r):
                if endpoint <= face or face == self.trigger:
                    continue
                self.protected.add(face)
        # Allocate two independent gates. A true instance adds a copy rule.
        gate = [self.fresh(self.palette-{2, 3}) for _ in range(2)]
        self.root = gate[0]
        self.signal(self.trigger, [tags(self.colors, next(
            f for f in self.born if self.trigger <= f and 3 not in tags(self.colors, f)))
            -tags(self.colors, self.trigger), self.extra | {3}])
        for g in gate:
            self.signal(g, [self.extra | {2}])
        for index in range(1+int(bit)):
            g = gate[index]
            z = self.point(2)
            self.logic(g | {z} | self.fresh(self.extra))
            for c in (0, 1):
                arm = g-{v for v in g if self.colors[v] == c} | {z}
                if not index and not c:
                    self.wire(arm, (c, 3), self.trigger, (3, 0))
                else:
                    self.wire(arm, (c, 3), gate[1-index], (3, 2))
        for face in self.pending-self.signals:
            self.box(face, 1)
        for face in self.protected:
            self.box(face, width)
        if h > 1 and r+h > e:
            # Additional (s-1)-faces cannot be used at the target.
            for k in subsets(self.all-tags(self.colors, self.trigger), h-1):
                for _ in range(width**(h-1)):
                    face = self.trigger | self.fresh(k)
                    self.plant(face)
                    for part in subsets(face, r):
                        if part != self.trigger:
                            self.box(part, width)
        for i in range(1, r):
            for face in self.touched(i, e):
                self.box(face, width)
        for i in range(r+1, p-1):
            for face in self.touched(i, p):
                self.box(face, width)
        self.records.remove(endpoint)

    def point(self, c):
        self.colors.append(c)
        return len(self.colors)-1

    def fresh(self, colors):
        return frozenset(self.point(c) for c in colors)

    def plant(self, f):
        assert len(f) == len(tags(self.colors, f))
        self.records.update(subsets(f, self.e))

    def box(self, x, width, palette=None):
        if palette is None:
            palette = self.all
        old = {self.colors[v]: v for v in x}
        groups = [([old[i]] if i in old else []) +
                  [self.point(i) for _ in range(width-int(i in old))] for i in palette]
        for group in combinations(groups, self.e):
            self.records.update(map(frozenset, product(*group)))

    def logic(self, f):
        assert len(f) == self.r+self.h
        self.plant(f)
        self.pending.update(subsets(f, self.r))

    def signal(self, face, reserved):
        assert face not in self.signals
        self.signals.add(face)
        missing = self.all-tags(self.colors, face)
        assert len(set(reserved)) == len(reserved)
        assert all(len(j) == self.h and j <= missing for j in reserved)
        for j in subsets(missing, self.h):
            if j not in reserved:
                self.logic(face | self.fresh(j))

    def wire(self, start, left, end, right):
        def flush(pair, colors):
            a, b = pair
            for c in colors:
                assert c not in (a, b)
                a, b = c, a
            return a, b

        front = sorted(tags(self.colors, start))
        back = sorted(tags(self.colors, end))
        src = flush(left, front)
        dst = flush(right[::-1], back)[::-1]
        middle = transitions(self.palette, src, dst)
        # Reversing the last flush exchanges added and removed colors.
        first, second = right[::-1]
        tail = []
        for c in back:
            tail.append(second)
            first, second = c, first
        pairs = list(zip(reversed(tail), reversed(back)))
        face = start
        a, b = left
        for c, target in [(v, None) for v in front+middle]+pairs:
            self.signal(face, [self.extra | {a}, self.extra | {b}])
            remove, = [v for v in face if self.colors[v] == c]
            if target is None:
                add = self.point(b)
            else:
                assert target == b
                add, = [v for v in end if self.colors[v] == b]
            self.logic(face | {add} | self.fresh(self.extra))
            face = face-{remove} | {add}
            a, b = c, a
        assert face == end and (a, b) == right

    def touched(self, i, j):
        return {x for f in self.born if len(f) >= j for x in subsets(f, i)
                if not self.key <= x}

    def scalar_masks(self):
        for j in range(self.p-1, self.e-1, -1):
            for i in range(j-1, 0, -1):
                top = cliques(self.records | {self.key}, self.e, j)[j]
                ceiling = max(scalar(top, i)[0].values())
                width = 1
                while width**(j-i) < ceiling:
                    width += 1
                for x in self.touched(i, j):
                    palette = set(tags(self.colors, x))
                    palette.update(sorted(self.all-palette)[:j-i])
                    self.box(x, width, palette)


def check(e, r, h, p, bit, width=1, short=False, masks=False):
    g = Host(e, r, h, p, bit, width, short)
    if masks:
        g.scalar_masks()
    before = cliques(g.records, e, p)
    after = cliques(g.records | {g.key}, e, p)
    assert not after[p+1]
    assert all(after[j]-before[j] == {x for f in g.born for x in subsets(f, j)
                                      if g.key <= x} for j in range(e, p+1))
    for f in g.born:
        for x in g.key:
            assert any(f-{x} < y for y in before[len(f)])
    changes = set()
    for j in range(e, p+1):
        for i in range(1, j):
            if masks:
                a, b = [scalar(source[j], i)[0] for source in (before, after)]
                assert all(a.get(x, 0) == b[x] for x in b if not g.key <= x), (e, r, h, i, j)
            if (short or e > r) and i != r:
                continue
            a, b = [test_table(g.colors, p, i, j, source[j]) for source in (before, after)]
            old = a({})
            new = b({})
            assert old <= new
            if any(not g.key <= x for x in new-old):
                changes.add((i, j))
            if (i, j) == (r, r+h):
                assert not old & g.signals
                assert (g.root in new) == (g.trigger in new) == bit
            if width > 1 and j < p:
                for k in subsets(range(p), j-i):
                    u = {k: 2}
                    assert not any(not g.key <= x for x in b(u)-a(u)), (e, r, h, i, j, k)
            if j == p and i == r:
                if short or e > r:
                    assert not after[p]-before[p]
                else:
                    f = next(iter(after[p]-before[p]))
                    x = next(x for x in subsets(f, r) if not g.key <= x)
                    key = frozenset(g.all-tags(g.colors, x))
                    n = sum(x < z for z in before[p])
                    assert x not in a({key: n+1}) and x in b({key: n+1})
    assert changes == ({(r, r+h)} if bit else set()), (e, r, h, p, short, changes)


def main():
    for size in range(4, 11):
        colors = set(range(size))
        pairs = [(a, b) for a in colors for b in colors if a != b]
        for x, y in product(pairs, repeat=2):
            state = x
            for z in transitions(colors, x, y):
                assert z not in state
                state = (z, state[0])
            assert state == y
    cases = [(2, 2, 1, 4), (2, 2, 2, 5), (2, 3, 1, 5), (2, 3, 2, 6),
             (3, 3, 2, 6), (3, 4, 1, 6), (3, 4, 2, 7), (2, 2, 1, 5)]
    for bit in (False, True):
        for case in cases:
            check(*case, bit, masks=case == cases[0])
        for case in [cases[0], cases[1], cases[2], cases[3], cases[4]]:
            check(*case, bit, short=True)
        for case in [(3, 2, 1, 4), (3, 2, 2, 5), (4, 2, 2, 5)]:
            check(*case, bit, masks=case[2] == 1)
        check(*cases[0], bit, width=2)
        check(*cases[1], bit, width=2)
    print('PASS. Routing on 4..10 colors and 36 physical hosts from rank-2 to rank-4 records.')


if __name__ == '__main__':
    main()
