"""Exact insertion stream for the support-two change bit under B<=3, L=0.

The two orientations use the same capped common-neighbor index. This is
a reference implementation. Python sets and dictionaries stand in for
timestamped RAM arrays. Tests can set small thresholds to force rollovers.
The user of the structure supplies the promises, never the new bicliques.
"""

from collections import Counter, defaultdict
from itertools import chain, islice, product


def combine(a, b, sign=1):
    return [[x + sign*y for x, y in zip(u, v)] for u, v in zip(a, b)]


def mul(a, b):
    """Strassen on power-of-two squares, using exact integer counts."""
    n = len(a)
    if n <= 2:
        return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)]
                for row in a]
    h = n//2

    def quarters(m):
        for i in (0, h):
            for j in (0, h):
                yield [row[j:j+h] for row in m[i:i+h]]

    x, y, z, w = quarters(a)
    e, f, g, k = quarters(b)
    p = mul(combine(x, w), combine(e, k))
    q = mul(combine(z, w), e)
    r = mul(x, combine(f, k, -1))
    s = mul(w, combine(g, e, -1))
    t = mul(combine(x, y), k)
    u = mul(combine(z, x, -1), combine(e, f))
    v = mul(combine(y, w, -1), combine(g, k))
    tl = combine(combine(combine(p, s), t, -1), v)
    br = combine(combine(combine(p, q, -1), r), u)
    return ([a+b for a, b in zip(tl, combine(r, t))] +
            [a+b for a, b in zip(combine(q, s), br)])


def neighbors(n, edges):
    result = [[] for _ in range(n)]
    for i, j in edges:
        result[i].append(j)
    return result


def remember(buf, item):
    if len(buf) < 3:
        buf.add(item)


class Side:
    """Rows are the sets being compared. Columns are their elements."""

    def __init__(self, n, m, edges, threshold, block, stats):
        self.t, self.g, self.stats = threshold, block, stats
        self.base = set(edges)
        self.rows = neighbors(n, self.base)
        self.cols = neighbors(m, ((c, i) for i, c in self.base))
        self.base_row = list(map(tuple, self.rows))
        self.base_col = list(map(tuple, self.cols))
        self.heavy = [i for i in range(n) if len(self.rows[i]) >= self.t]
        self.heavy_set = set(self.heavy)
        self.big = [c for c in range(m) if len(self.cols[c]) >= self.t]
        self.big_set = set(self.big)
        self.blocks = [self.heavy[i:i+self.g] for i in range(0, len(self.heavy), self.g)]
        self.group = {i: b for b, rows in enumerate(self.blocks) for i in rows}
        self.diff, self.common = {}, Counter()
        self.build()
        self.delta, self.times = [], {}
        self.col_edits = defaultdict(list)
        self.row_edits = defaultdict(list)
        self.dirty = set()
        self.promoted = set()
        self.stack = []

    def build(self):
        # Counts over the heavy-row blocks. Light base columns are scanned.
        g = self.g
        panels = [self.big[i:i+g] for i in range(0, len(self.big), g)]
        for c in self.big:
            for d in [None]+self.big:
                self.diff[c, d] = []
        for block in self.blocks:
            def matrix(rows, cols):
                return [[int(i < len(rows) and j < len(cols) and
                             (rows[i], cols[j]) in self.base)
                         for j in range(g)] for i in range(g)]

            def transpose(a):
                return list(map(list, zip(*a)))

            for cols in panels:
                left = transpose(matrix(block, cols))
                degree = list(map(sum, left))
                for i, c in enumerate(cols):
                    self.diff[c, None].append(degree[i])
                for other in panels:
                    both = mul(left, matrix(block, other))
                    for i, c in enumerate(cols):
                        for j, d in enumerate(other):
                            self.diff[c, d].append(degree[i]-both[i][j])
                for other in self.blocks:
                    both = mul(transpose(left), transpose(matrix(other, cols)))
                    for i, x in enumerate(block):
                        for j, y in enumerate(other):
                            self.common[x, y] += both[i][j]
        for c, rows in enumerate(self.cols):
            if c not in self.big_set:
                small = [i for i in rows if i in self.heavy_set]
                for x, y in product(small, repeat=2):
                    self.common[x, y] += 1

    def has(self, i, c, time):
        return (i, c) in self.base or self.times.get((i, c), time+1) < time

    def difference(self, c, d, time, extra):
        """Stream N(c) minus N(d) just before this update. None denotes empty."""
        def test(i):
            return self.has(i, c, time) and (d is None or not self.has(i, d, time))

        if c not in self.big_set:
            for i in self.cols[c]:
                if (i in self.heavy_set or i in extra) and test(i):
                    yield i
            return
        for i in extra:
            if test(i):
                yield i
        old = d if d in self.big_set else None
        counts = self.diff[c, old].copy()
        repair = set(self.col_edits[c])
        if d is not None:
            repair.update(self.col_edits[d] if old is not None else self.cols[d])
        for i in repair:
            if i in self.group:
                was = (i, c) in self.base and (old is None or (i, old) not in self.base)
                counts[self.group[i]] += int(test(i)) - int(was)
        self.stats['patches'] += bool(repair)
        for block, size in zip(self.blocks, counts):
            if size:
                self.stats['block scans'] += 1
                for i in block:
                    if test(i):
                        yield i

    def report(self, c, time, extra, table):
        """Defer writes until all currently unsaturated rows are known."""
        avoid = (None,)
        for depth in range(4):
            out = set()
            for i in chain.from_iterable(self.difference(c, d, time, extra) for d in avoid):
                if len(table[i]) == 3:
                    self.stats['pivots'] += 1
                    avoid = tuple(table[i])
                    break
                out.add(i)
            else:
                self.stats['depth'] = max(depth, self.stats['depth'])
                return out
        raise ValueError('more than three strictly descending profiles')

    def summarize(self, start, end):
        # Decisions about activity and dirty columns use only this closed prefix.
        freq = Counter(i for i, c in self.delta[start:end])
        raw = {i: [] for i in freq if freq[i] < self.t}
        tables = {i: defaultdict(set) for i in freq if freq[i] >= self.t}
        self.stats['active'] += len(tables)
        extra = self.promoted
        for time in range(start, end):
            x, c = self.delta[time]
            if x in raw:
                raw[x].append(c)
            if c in self.dirty:
                self.stats['omitted'] += 1
                continue
            if x in tables:
                for i in self.report(c, time, extra, tables[x]):
                    remember(tables[x][i], c)
            if x in self.heavy_set or x in extra:
                for r, table in tables.items():
                    if start <= self.times.get((r, c), -1) < time:
                        remember(table[x], c)
                        self.stats['late hits'] += 1
        return start, end, raw, tables

    def add(self, x, c):
        time = len(self.delta)
        self.times[x, c] = time
        self.delta.append((x, c))
        self.rows[x].append(c)
        self.cols[c].append(x)
        self.col_edits[c].append(x)
        self.row_edits[x].append(c)
        if len(self.col_edits[c]) >= self.t:
            self.dirty.add(c)
        if len(self.row_edits[x]) >= self.t and x not in self.heavy_set:
            self.promoted.add(x)
        start = time
        while self.stack and self.stack[-1][1]-self.stack[-1][0] == time+1-start:
            start = self.stack.pop()[0]
        self.stack.append(self.summarize(start, time+1))

    def count(self, x, y):
        """Return min(3, number of current common columns)."""
        if x == y:
            return min(3, len(self.rows[x]))
        now = len(self.delta)
        if x in self.heavy_set and y in self.heavy_set:
            old = self.common[x, y]
        else:
            a, b = (x, y) if x not in self.heavy_set else (y, x)
            old = sum((b, c) in self.base for c in self.base_row[a])
        if old >= 3:
            return 3
        found = set()

        def check(c):
            if ((x, c) not in self.base or (y, c) not in self.base) and (
                    self.has(x, c, now) and self.has(y, c, now)):
                remember(found, c)

        for c in self.dirty:
            check(c)
        for a, b in ((x, y), (y, x)):
            if a not in self.heavy_set:
                for c in chain(self.base_row[a], islice(self.row_edits[a], self.t)):
                    check(c)
            for _, _, raw, tables in self.stack:
                if a in tables:
                    found.update(tables[a].get(b, ()))
                else:
                    for c in raw.get(a, ()):
                        check(c)
        return min(3, old+len(found))


class TwoLayer:
    def __init__(self, n, m, cells, limit, threshold=None, block=None):
        # limit bounds rows + columns + final cells. k is a power of two.
        k = 1
        while k**72 < limit:
            k *= 2
        self.t = k**35 if threshold is None else threshold
        self.g = k**33 if block is None else block
        assert self.t > 0 and self.g > 0 and not (self.g & (self.g-1))
        # Never pad a tiny problem to an enormous theoretical block.
        self.g = min(self.g, 1 << (max(n, m, 1)-1).bit_length())
        self.n, self.m = n, m
        self.cells = set(cells)
        self.stats = Counter()
        self.rebuild()

    def rebuild(self):
        self.row = Side(self.n, self.m, self.cells, self.t, self.g, self.stats)
        self.col = Side(self.m, self.n, ((c, r) for r, c in self.cells),
                        self.t, self.g, self.stats)
        self.stats['epochs'] += 1

    def axis(self, edge, col):
        if len(edge) >= 3:
            return True
        return len(edge) == 2 and col.count(*edge) == 3

    def insert(self, x, y):
        if (x, y) in self.cells:
            raise ValueError('not a missing cell')
        if len(self.row.delta) == self.t**2:
            self.rebuild()
        a, t = self.col.rows[y], self.row.rows[x]
        if not self.axis(a, self.row):
            answer = sum(self.row.count(x, i) for i in a) >= 2
        elif not self.axis(t, self.col):
            answer = sum(self.col.count(y, j) for j in t) >= 2
        else:
            answer = False
        self.cells.add((x, y))
        self.row.add(x, y)
        self.col.add(y, x)
        return answer
