"""Joint net changes of maximal faces with bounded local defects.

Defects are unordered pairs. Each vertex has a hereditary acceptance test
for sets of its defective neighbors, with an absolute cardinality bound d.
For k-plexes take missing edges and d=k-1.
"""
from itertools import combinations

from enumerate_delta import maximal, prefix
from net_cap import bounded, Overflow
from net_delta import Search, compare
from rank_cap import lists


def small(S, d):
    for size in range(min(d, len(S))+1):
        yield from map(frozenset, combinations(sorted(S), size))


class Defects:
    def __init__(self, vertices, bad, d, allow=lambda v, s: True):
        self.V = frozenset(vertices)
        self.d = d
        self.N = {v: set() for v in self.V}
        for a, b in bad:
            self.N[a].add(b)
            self.N[b].add(a)
        self.allow = allow
        self.bans = set()
        for x in self.V:
            for s in small(self.N[x], d+1):
                f = s | {x}
                if not self.ok(f) and all(self.ok(f-{v}) for v in f):
                    self.bans.add(f)
        self.domains = {}
        for x in self.V:
            domains = set()
            for c in small(self.V-{x}, d*d):
                if not self.ok(c | {x}):
                    continue
                excluded = {x}
                for v in (self.N[x] & c) | {x}:
                    excluded.update(self.N[v]-c)
                domains.add(self.V-excluded)
            self.domains[x] = domains
        self.h = 1+max(map(len, self.domains.values()), default=0)

    def ok(self, s):
        for x in s:
            a = self.N[x] & s
            if len(a) > self.d or not self.allow(x, frozenset(a)):
                return False
        return True

    def local(self, s, x):
        yield s
        for y in self.domains[x]:
            yield (s & y) | {x}

    def static(self):
        return prefix(self.V, self.ok, self.local)


class DefectSearch(Search):
    def __init__(self, a, b, sign):
        self.V, self.order = a.V, sorted(a.V)
        self.sign, self.span = sign, None
        self.rules = a.ok, a.local
        self.reverse_local = b.local
        self.ok, self.other, self.model = a.ok, b.ok, a
        direct = [(f, self.V) for f in b.bans if self.ok(f)]
        regions = {(f-{x}, y) for f in a.bans if self.other(f)
                   for x in f for y in b.domains[x] if f-{x} <= y}
        self.jobs = direct, list(regions)


def tasks(a, b):
    if a.V != b.V:
        raise ValueError('The snapshots must have the same vertex set')
    return DefectSearch(a, b, '-'), DefectSearch(b, a, '+')


def joint(a, b):
    for sign, s, _, _ in compare(a.V, tasks(a, b), max(a.h, b.h)):
        yield sign, s


def joint_cap(a, b, cap):
    factor = 1+len(a.V)*max(a.h, b.h)

    def results():
        for t in tasks(a, b):
            for phase, jobs in enumerate(t.jobs):
                limit = factor*cap if phase else cap
                for seed, domain in jobs:
                    for s in lists(domain, t.model.bans, t.model.d+2, limit, seed):
                        if not phase or (maximal(t.ok, t.V, s) and t.other(s)
                                         and not maximal(t.other, t.V, s)):
                            yield t.sign, s

    try:
        return bounded(results(), cap)
    except Overflow:
        return None
