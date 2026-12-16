"""Exact cuts for fixed coloured incidence stars and the global negative-history index."""
from collections import Counter


class Star:
    def __init__(self, a, b):
        """A centre needs a[i] leaves of colour i. Such a leaf needs b[i] centres."""
        self.a, self.b = tuple(a), tuple(b)
        assert len(a) == len(b) >= 2 and min(a) >= 1 and min(b) >= 1
        self.colours = range(len(a))
        self.heavy = [i for i in self.colours if b[i] > 1]
        self.light = [i for i in self.colours if b[i] == 1]
        self.A, self.B = max(a), max(b)
        self.c = max((a[i] for i in self.light), default=0)
        self.member_cut = max(self.A, self.B)
        self.kind = 'AC0'
        if not self.heavy:
            self.global_cut = 0
        elif len(self.heavy) == 1:
            i, = self.heavy
            if a[i] == 1:
                self.global_cut = max(self.c, self.B // 2)
            else:
                self.kind = 'L' if a[i] == b[i] == 2 else 'P'
                self.global_cut = max(self.c, a[i]-1, b[i]-1)
        else:
            linear = len(self.heavy) == 2 and all(
                a[i] == 1 and b[i] == 2 for i in self.heavy)
            self.kind = 'NL' if linear else 'P'
            self.global_cut = max(self.A, self.B-1)

    def parallel(self, peers, *, supplied, designated):
        if not supplied:
            return self.kind
        cut = self.member_cut if designated else self.global_cut
        return 'AC0' if peers >= cut else self.kind


def peel(s, labels, n, edges):
    """Independent hyperedge peeling, returning the leaves and the surviving record IDs."""
    rows = [set() for _ in range(n)]
    for y, x in edges:
        rows[y].add(x)
    active = set(range(n))
    while True:
        d = Counter(x for y in active for x in rows[y])
        leaves = {x for x, count in d.items() if count >= s.b[labels[x]]}
        fresh = set()
        for y in active:
            colours = Counter(labels[x] for x in rows[y] & leaves)
            if all(colours[i] >= s.a[i] for i in s.colours):
                fresh.add(y)
        if fresh == active:
            return leaves, active
        active = fresh


class Scores:
    """Coverage updates shared by fixed and growing sets of indexed rows."""

    def refresh(self, x, neighbours):
        for y in neighbours:
            if self.score[y] < len(neighbours):
                self.score[y], self.arg[y] = len(neighbours), x

    def top(self, y, z):
        # z is an arbitrary dead heavy neighbour. Discard witnesses outside y's row.
        return max((self.score[r], self.arg[r]) for r in self.near(z)
                   if self.arg[r] in self.g.row[y])

    def batch(self, y, representative, z):
        # The new centre has not entered the ready lists yet.
        value, x = self.top(y, z)
        if value + 1 >= self.p:
            return True
        self.links[representative].append(y)
        self.refresh(x, self.near(x))
        return False


class Half(Scores):
    """Only dead heavy leaves are indexed. All adjacency is held by the caller."""

    def __init__(self, g, heavy):
        self.g, self.p = g, g.s.B
        self.dead = {x for x, i in enumerate(g.labels) if i == heavy and x not in g.leaves}
        self.base = {x: {y for y in g.col[x] if g.ready(y)} for x in self.dead}
        self.links = [[] for _ in g.row]
        self.arg = [None for _ in g.row]
        self.score = [0 for _ in g.row]
        for x in self.dead:
            self.refresh(x, self.base[x])

    def near(self, x):
        # Every link starts at an older centre and has bounded fan-out.
        found = set(self.base[x])
        todo = list(found)
        for y in todo:
            for z in self.links[y]:
                if z not in found and z in self.g.col[x]:
                    found.add(z)
                    todo.append(z)
        return found

    def point(self, x, y):
        self.base[x].add(y)
        a = self.near(x)
        if len(a) >= self.p:
            return True
        self.refresh(x, a)
        return False


class Global:
    """Count from a preloaded graph. Rebuild on yes. Peers are an input promise.

    Hash sets implement membership here. Direct addressing gives the claimed
    deterministic bounds. No peer names need to be discovered by the index.
    """

    def __init__(self, s, labels, n, edges):
        labels, edges = tuple(labels), tuple(edges)
        self.s, self.labels = s, labels
        self.row = [set() for _ in range(n)]
        self.col = [set() for _ in labels]
        self.counts = [Counter() for _ in range(n)]
        self.sample = [dict() for _ in range(n)]
        self.leaves, self.live = peel(s, labels, n, edges)
        self.hits = [False]*n
        for y, x in edges:
            self.add(y, x)
        self.half = None
        if len(s.heavy) == 1:
            h, = s.heavy
            if s.a[h] == 1:
                self.half = Half(self, h)
            else:
                self.degree = {x: sum(self.ready(y) for y in self.col[x])
                               for x, i in enumerate(labels) if i == h and x not in self.leaves}

    def add(self, y, x):
        assert x not in self.row[y]
        i = self.labels[x]
        self.row[y].add(x)
        self.col[x].add(y)
        self.counts[y][i] += 1
        # For the one-heavy cyclic case we need the entire short list when
        # the heavy quota fails. Keep only a bounded prefix for each colour.
        a = self.sample[y].setdefault(i, [])
        if len(a) < self.s.a[i]:
            a.append(x)
        if i in self.s.heavy and x in self.leaves:
            self.hits[y] = True

    def ready(self, y):
        return all(self.counts[y][i] >= self.s.a[i] for i in self.s.light)

    def full(self, y):
        return all(self.counts[y][i] >= self.s.a[i] for i in self.s.colours)

    def insert(self, y, x, center_marked, representative=None):
        """Require at least s.global_cut peers and one name if that cut is positive."""
        if self.s.global_cut:
            assert representative is not None
        was = self.ready(y)
        self.add(y, x)
        answer = self._report(y, x, center_marked, representative, was)
        if answer:
            self.__init__(self.s, self.labels, len(self.row),
                          {(r, v) for r, xs in enumerate(self.row) for v in xs})
        return answer

    def _report(self, y, x, mark, rep, was):
        s, i = self.s, self.labels[x]
        new = x not in self.leaves or y not in self.live
        if not s.heavy:
            return new and self.full(y)
        if len(s.heavy) > 1:
            if mark:
                return new and self.full(y)
            return x not in self.leaves and rep in self.leaves
        h, = s.heavy
        if not self.ready(y):
            return False
        if i != h:
            if was:
                return y in self.live and x not in self.leaves
            # A marked light leaf has enough peers that it cannot change readiness.
            assert mark
            if self.half:
                if self.hits[y]:
                    return True
                heavy = self.sample[y].get(h)
                return bool(heavy) and self.half.batch(y, rep, heavy[0])
            if self.full(y):
                return True
            for v in self.sample[y].get(h, ()):
                if v in self.degree:
                    self.degree[v] += 1
            return False
        if self.half:
            if x in self.leaves:
                return y not in self.live
            return self.half.point(x, y)
        if x not in self.leaves:
            self.degree[x] += 1
        if mark:
            return new and self.full(y)
        return new and (x in self.leaves or self.degree[x] >= s.B)


def witnesses(s, labels, n, edges, pin=None):
    """Full position cliques in either acyclic case, optionally forced through one edit.

    Output is (heavy leaf or None, ordered (centre, tuple of light positions) pairs).
    Positions are distinct. A light leaf may recur at different centres.
    """
    if s.kind != 'AC0':
        raise ValueError("the incidence rule has recursive demands")
    heavy = s.heavy[0] if s.heavy else None
    width = 1 if heavy is None else s.B
    by_colour = [[[] for _ in s.colours] for _ in range(n)]
    for y, x in edges:
        by_colour[y][labels[x]].append(x)
    ready = [y for y, group in enumerate(by_colour)
             if all(len(group[i]) >= s.a[i] for i in s.light)]
    eligible = {}
    if heavy is None:
        if ready:
            eligible[None] = ready
    else:
        for y in ready:
            for x in by_colour[y][heavy]:
                eligible.setdefault(x, []).append(y)
    eligible = {x: ys for x, ys in eligible.items() if len(ys) >= width}
    if pin is None:
        roots = eligible
    else:
        y, v = pin
        if (y, v) not in edges or y not in ready:
            return
        if heavy is None:
            roots = [None] if None in eligible else []
        elif labels[v] == heavy:
            roots = [v] if v in eligible else []
        else:
            roots = [x for x in by_colour[y][heavy] if x in eligible]

    def orders(pool, k, fixed=None):
        # Reserve a fixed position before selecting the other distinct entries.
        def walk(t, taken, output):
            if t == k:
                yield output
            elif fixed is not None and t == fixed[0]:
                yield from walk(t+1, taken, output+(fixed[1],))
            else:
                for value in pool:
                    if value not in taken:
                        yield from walk(t+1, taken | {value}, output+(value,))
        yield from walk(0, set() if fixed is None else {fixed[1]}, ())

    def finish(ys, j, assignments):
        if j == len(ys) * len(s.light):
            count = sum(s.a[i] for i in s.light)
            yield tuple((w, assignments[t*count:(t+1)*count]) for t, w in enumerate(ys))
            return
        w = ys[j // len(s.light)]
        i = s.light[j % len(s.light)]
        fixed = (range(s.a[i]) if pin is not None and w == pin[0] and labels[pin[1]] == i
                 else (None,))
        for index in fixed:
            pair = (index, pin[1]) if index is not None else None
            for order in orders(by_colour[w][i], s.a[i], pair):
                yield from finish(ys, j+1, assignments + order)

    for x in roots:
        for slot in (range(width) if pin is not None else (None,)):
            fixed = None if slot is None else (slot, pin[0])
            for ys in orders(eligible[x], width, fixed):
                for block in finish(ys, 0, ()):
                    yield x, block
