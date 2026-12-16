"""Full support-two membership and changes under B<=3, L=0.

The two orientations use the same capped common-neighbor index. This is
a reference implementation. Python sets and dictionaries stand in for
timestamped RAM arrays. Tests can set small thresholds to force rollovers.
The user of the structure supplies the promises, never the new bicliques.
"""

from collections import Counter, defaultdict
from itertools import chain, islice, product

from check_caps import butterflies, labels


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
    return [sorted(row) for row in result]


def remember(buf, item):
    if len(buf) < 3:
        buf.add(item)


class Prefix:
    """The first t entries of each column persist across epoch boundaries."""

    def __init__(self, m, edges, t):
        self.t = t
        self.rows = [set() for _ in range(m)]
        self.counts, self.sums = Counter(), Counter()
        for i, c in edges:
            self.add(i, c)

    def add(self, i, c):
        early = self.rows[c]
        if len(early) >= self.t:
            return
        for j in early:
            for pair in ((i, j), (j, i)):
                self.counts[pair] += 1
                self.sums[pair] += c
        early.add(i)


class Side:
    """Rows are the sets being compared. Columns are their elements."""

    def __init__(self, n, m, edges, threshold, block, stats, prefix):
        self.prefix = prefix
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
        self.diff, self.common, self.sums = {}, Counter(), Counter()
        self.build()
        self.delta, self.times = [], {}
        self.col_edits = defaultdict(list)
        self.row_edits = defaultdict(list)
        self.dirty = set()
        self.promoted = set()
        self.stack = []

    def build(self):
        # Counts over the heavy-row blocks. Light columns already contribute through the prefix.
        g = self.g
        panels = [self.big[i:i+g] for i in range(0, len(self.big), g)]
        for c in self.big:
            for d in [None]+self.big:
                self.diff[c, d] = []
        # Snapshot ONLY heavy pairs. The prefix counters continue changing.
        for x, y in product(self.heavy, repeat=2):
            self.common[x, y] = self.prefix.counts[x, y]
            self.sums[x, y] = self.prefix.sums[x, y]
        for block in self.blocks:
            def matrix(rows, cols, early=False):
                return [[int(i < len(rows) and j < len(cols) and
                             (rows[i], cols[j]) in self.base and
                             (not early or rows[i] in self.prefix.rows[cols[j]]))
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
                # Pairs not covered by the prefix occur only in big columns.
                for early, sign in ((False, 1), (True, -1)):
                    panel = matrix(block, cols, early)
                    weighted = [[v*cols[j] if j < len(cols) else 0
                                 for j, v in enumerate(row)] for row in panel]
                    for other in self.blocks:
                        right = transpose(matrix(other, cols, early))
                        both = mul(panel, right)
                        sums = mul(weighted, right)
                        for i, x in enumerate(block):
                            for j, y in enumerate(other):
                                if x != y:
                                    self.common[x, y] += sign*both[i][j]
                                    self.sums[x, y] += sign*sums[i][j]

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

    def record(self, x, c):
        """Append to the log independently of the segment merge schedule."""
        time = len(self.delta)
        self.prefix.add(x, c)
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

    def add(self, x, c):
        time = len(self.delta)
        self.record(x, c)
        start = time
        while self.stack and self.stack[-1][1]-self.stack[-1][0] == time+1-start:
            start = self.stack.pop()[0]
        self.stack.append(self.summarize(start, time+1))

    def count(self, x, y):
        return self.lookup(x, y)[0]

    def lookup(self, x, y):
        """Capped count plus the common column when there is exactly one."""
        if x == y:
            return min(3, len(self.rows[x])), self.rows[x][0] if len(self.rows[x]) == 1 else None
        now = len(self.delta)
        if x in self.heavy_set and y in self.heavy_set:
            old, total = self.common[x, y], self.sums[x, y]
        else:
            a, b = (x, y) if x not in self.heavy_set else (y, x)
            shared = [c for c in self.base_row[a] if (b, c) in self.base]
            old, total = len(shared), sum(shared)
        if old >= 3:
            return 3, None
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
        size = min(3, old+len(found))
        return size, total+sum(found) if size == 1 else None


class TwoLayer:
    def __init__(self, n, m, cells, limit, threshold=None, block=None, *, birth_limit=3):
        # The caller promises this bound on every step, just like L=0.
        if birth_limit not in (1, 2, 3):
            raise ValueError('birth_limit must be 1, 2, or 3')
        self.birth_limit = birth_limit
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
        self.live = {e for e, k in labels(self.cells, butterflies(self.cells)).items() if k >= 2}
        self.changes = set()
        self.prefix = Prefix(m, self.cells, self.t)
        self.dual = Prefix(n, ((y, x) for x, y in self.cells), self.t)
        # Initial cross counts. Two opposite arms determine one middle cell.
        self.start = Counter()
        for (i, y), (x, j) in product(self.cells, repeat=2):
            if (x, y) not in self.cells and (i, j) in self.cells:
                self.start[x, y] += 1
        self.new_row = [[] for _ in range(n)]
        self.new_col = [[] for _ in range(m)]
        self.stats = Counter()
        self.rebuild()

    def rebuild(self):
        self.row = Side(self.n, self.m, self.cells, self.t, self.g, self.stats, self.prefix)
        self.col = Side(self.m, self.n, ((c, r) for r, c in self.cells),
                        self.t, self.g, self.stats, self.dual)
        self.stats['epochs'] += 1

    def axis(self, edge, col):
        if len(edge) >= 3:
            return True
        return len(edge) == 2 and col.count(*edge) == 3

    def contains(self, x, y):
        return (x, y) in self.live

    def incident(self, x, y, i, row, col):
        # A cross cell (i,j) has a partner in its row or its column.
        size, j = row.lookup(x, i)
        return size >= 2 or (size == 1 and col.count(y, j) >= 2)

    def born_live(self, x, y, a, t):
        if len(a) <= 2:
            return sum(self.row.count(x, i) for i in a) >= 2
        if len(t) <= 2:
            return sum(self.col.count(y, j) for j in t) >= 2
        if self.start[x, y] >= 2:
            return True
        if sum(self.row.count(x, i) for i in a[:2]) >= 2:
            return True
        if sum(self.col.count(y, j) for j in t[:2]) >= 2:
            return True
        # Under the tighter promise, every nonempty cross has a full
        # row or column. Both two-element samples missed, so it is empty.
        if self.birth_limit <= 2:
            return False
        # No other row or column covers the enlarged endpoint. Both
        # endpoints are now finished for the rest of this promised stream.
        self.stats['terminal scans'] += 1
        self.stats['arms charged'] += len(self.new_col[y])+len(self.new_row[x])
        if any(self.incident(x, y, i, self.row, self.col) for i in self.new_col[y]):
            return True
        return any(self.incident(y, x, j, self.col, self.row) for j in self.new_row[x])

    def insert(self, x, y):
        if (x, y) in self.cells:
            raise ValueError('not a missing cell')
        if len(self.row.delta) == self.t**2:
            self.rebuild()
        a, t = self.col.rows[y], self.row.rows[x]
        self.changes = set()
        if self.born_live(x, y, a, t):
            self.live.add((x, y))
            if not self.axis(a, self.row):
                self.changes.update((i, y) for i in a if self.row.count(x, i))
            if not self.axis(t, self.col):
                self.changes.update((x, j) for j in t if self.col.count(y, j))
            self.live.update(self.changes)
        self.cells.add((x, y))
        self.new_row[x].append(y)
        self.new_col[y].append(x)
        self.row.add(x, y)
        self.col.add(y, x)
        return bool(self.changes)
