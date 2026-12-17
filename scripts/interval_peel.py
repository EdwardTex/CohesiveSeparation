"""Exact scalar peeling with keyed contributions to demand intervals.

Each object has at least one entry in owners, one per demand. A rule
(dependencies, key, lo, hi) covers the half-open interval [lo,hi) while
all its dependencies are live. Each key counts once at each demand.
Object ids and keys are integers. No expansion into demand-witness pairs.
"""
from bisect import bisect_left, bisect_right
from collections import defaultdict
from math import inf


class Minimum:
    """Range add, argmin, and permanent masking. Unpushed tags stay local."""
    def __init__(self, n):
        self.size = s = 1 << (n-1).bit_length()
        self.tag = [0]*(2*s)
        self.best = [(inf, -1)]*s+[(0 if i < n else inf, i) for i in range(s)]
        for p in range(s-1, 0, -1):
            self.best[p] = min(self.best[2*p], self.best[2*p+1])

    def add(self, lo, hi, value):
        def rec(i, l, h):
            if hi <= l or h <= lo:
                return
            if lo <= l and h <= hi:
                self.tag[i] += value
                v, j = self.best[i]
                self.best[i] = v+value, j
                return
            m = (l+h)//2
            rec(i*2, l, m)
            rec(i*2+1, m, h)
            v, j = min(self.best[2*i], self.best[2*i+1])
            self.best[i] = v+self.tag[i], j

        rec(1, 0, self.size)

    def drop(self, i):
        self.add(i, i+1, inf)


def decompose(owners, rules):
    if not owners:
        return {}
    demands = defaultdict(list)
    for i, owner in enumerate(owners):
        demands[owner].append(i)
    rules = list(rules)
    by_key, dependencies = defaultdict(list), defaultdict(list)
    for i, (deps, key, lo, hi) in enumerate(rules):
        if not 0 <= lo < hi <= len(owners):
            raise ValueError('invalid demand interval')
        by_key[key].append(i)
        for obj in deps:
            if obj not in demands:
                raise ValueError('dependency has no demand')
            dependencies[obj].append(i)
    counts = Minimum(len(owners))
    cells = {}
    spans = {}
    for key, indices in by_key.items():
        cuts = sorted({z for i in indices for z in rules[i][2:]})
        cover = Minimum(len(cuts)-1)
        cells[key] = cuts, cover
        for i in indices:
            _, _, a, b = rules[i]
            spans[i] = l, h = bisect_left(cuts, a), bisect_left(cuts, b)
            cover.add(l, h, 1)
        counts.add(cuts[0], cuts[-1], 1)

    def uncover(key):
        cuts, cover = cells[key]
        while cover.best[1][0] == 0:
            _, j = cover.best[1]
            counts.add(cuts[j], cuts[j+1], -1)
            cover.drop(j)

    for key in cells:
        uncover(key)
    levels, removed = {}, [False]*len(rules)
    floor = 0
    while len(levels) < len(demands):
        value, pos = counts.best[1]
        assert 0 <= value < inf
        owner = owners[pos]
        floor = max(floor, value)
        levels[owner] = floor
        for j in demands[owner]:
            counts.drop(j)
        for i in dependencies[owner]:
            if not removed[i]:
                removed[i] = True
                key = rules[i][1]
                cells[key][1].add(*spans[i], -1)
                uncover(key)
    return levels


def temporal(events, radius, truss=False, distinct=False):
    """events is a list of (time, endpoint, endpoint), identity by index.
    distinct=True counts neighbors in Core and third vertices in Truss.
    """
    if radius < 0:
        raise ValueError('negative radius')
    stars, groups = defaultdict(list), defaultdict(list)
    for i, (time, a, b) in enumerate(events):
        if a == b:
            raise ValueError('loop')
        for x, y in ((a, b), (b, a)):
            stars[x].append((time, i, y))
        if truss:
            groups[min(a, b), max(a, b)].append((time, i))
    owners, ranges, rules = [], {}, []
    for x, row in (groups if truss else stars).items():
        row.sort()
        ranges[x] = len(owners), [e[0] for e in row]
        owners.extend(e[1] for e in row)

    def send(group, lo, hi, deps, key):
        if group in ranges:
            base, dates = ranges[group]
            left = base+bisect_left(dates, lo)
            right = base+bisect_right(dates, hi)
            if left < right:
                rules.append((deps, key, left, right))

    for x, row in stars.items():
        row.sort()
        first = 0
        for j, (t, i, y) in enumerate(row):
            if not truss:
                send(x, t-radius, t+radius, [i], y if distinct else i)
                continue
            while row[first][0]+radius < t:
                first += 1
            for z in range(first, j):
                s, h, w = row[z]
                if y != w:
                    send((min(w, y), max(w, y)), t-radius, s+radius,
                         [i, h], x if distinct else i*len(events)+h)
    return decompose(owners, rules)
