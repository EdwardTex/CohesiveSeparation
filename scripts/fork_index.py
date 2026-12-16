"""Bounded ridge incidence and bounded births. See docs/FORK.md.

Reference implementation: build static tables lazily, return actual
sets instead of word-sized identifiers. Only the proof uses full
direct addressing. No maximal solutions of the initial graph needed.
"""

from collections import defaultdict
from itertools import combinations, islice
from math import comb


def subsets(s, r):
    return map(frozenset, combinations(s, r))


def bound(p, k, d):
    b = d * comb(p+k-1, p-1)
    t = d
    for _ in range(p-1):
        t = 1+b*t
    return t


class ForkIndex:
    def __init__(self, domain, base, p, budget, degree):
        self.vertices = frozenset(domain)
        self.base = frozenset(base)
        self.p, self.k, self.d = p, budget, degree
        self.limit = bound(p, budget, degree)
        self.now = set(base)
        self.added = defaultdict(set)
        self.log = []
        self.initial = {}
        self.holes = {}
        self.shortcuts = {}

    def ok(self, s):
        return all(f in self.now for f in subsets(s, self.p))

    def envelope(self, seed):
        ridges = list(subsets(seed, self.p-1))
        if seed not in self.initial:
            self.initial[seed] = seed | {v for v in self.vertices-seed
                                        if all(r | {v} in self.base for r in ridges)}
        base = self.initial[seed]
        more = set().union(*(self.added[r] for r in ridges)) - base
        return base | {v for v in more if self.ok(seed | {v})}

    def obstruction(self, points):
        if points not in self.holes:
            missing = (f for f in subsets(points, self.p) if f not in self.base)
            self.holes[points] = list(islice(missing, self.limit+1))
        tests = self.holes[points]
        for f in tests:
            if f not in self.now:
                return f
        if len(tests) > self.limit:
            # Their union alone exceeds the capacity of any current face.
            union = set().union(*tests)
            return next(f for f in subsets(union, self.p) if f not in self.now)
        return None

    def one(self, seed):
        for _ in range(self.k):
            points = self.envelope(seed)
            bad = self.obstruction(points)
            if bad is None:
                return points
            conflict = bad - seed
            for v in sorted(conflict):
                if not self.ok(seed | (conflict-{v})):
                    conflict -= {v}
            assert len(conflict) >= 2
            seed |= {min(conflict)}
        raise AssertionError('birth budget violated')

    def mask(self, e, points):
        limit = min(self.p, self.k-1)
        if limit < 2:
            return frozenset()

        def scan():
            for i in range(1, limit+1):
                for core in subsets(e, self.p-i):
                    for outside in subsets(points-e, i-1):
                        ridge = core | outside
                        for v in self.added[ridge]:
                            yield ridge | {v}

        source = self.log if len(self.log) < len(points)**(limit-1) else scan()
        return frozenset(f for f in source if f != e and len(f-e) <= limit
                         and self.ok(e | f))

    def escape(self, e, used, mask):
        key = (e, tuple(used), mask)
        if key not in self.shortcuts:
            # A prepaid query depending only on the listed keys.
            def allowed(seed):
                return all(f == e or f in mask or f in self.base
                           for f in subsets(seed, self.p))
            self.shortcuts[key] = next((e | t for i in range(1, len(used)+1)
                                        for t in subsets(self.vertices-e, i)
                                        if all(not t <= a for a in used) and allowed(e | t)),
                                       None)
        return self.shortcuts[key]

    def insert(self, e):
        e = frozenset(e)
        assert e not in self.now and len(e) == self.p
        self.log.append(e)
        self.now.add(e)
        for v in e:
            self.added[e-{v}].add(v)
            assert len(self.added[e-{v}]) <= self.d
        if self.k == 1:
            return [self.envelope(e)]
        points = self.envelope(e)
        if self.k == 2:
            f = self.obstruction(points)
            if f is None:
                return [points]
            a, b = next((u,v) for u,v in combinations(f-e,2)
                        if not self.ok(e | {u,v}))
            return [self.envelope(e | {a}), self.envelope(e | {b})]
        mask = self.mask(e, points)
        assert len(mask) <= self.k*self.limit
        out = [self.one(e)]
        while len(out) < self.k:
            seed = self.escape(e, out, mask)
            if seed is None:
                break
            out.append(self.one(seed))
        return out

    def losses(self, e, born):
        out = []
        for c in born:
            for x in e:
                old = c-{x}
                # Every extension except x is unaffected by e.
                if self.envelope(old) == c:
                    out.append(old)
        return out
