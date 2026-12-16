"""Static graph of compatible insertions. See docs/COUPLES.md.

Reference code materializes sets, feasible faces and tabulations on demand.
Only the preloaded graph, alphabet and p enter the fixed graph.
"""

from collections import defaultdict

from fork_index import subsets
from section_index import SectionIndex


def clean(base, p, e, f):
    return e != f and all(g == e or g == f or g in base for g in subsets(e | f,p))


def graph(base, p, alphabet, distances):
    return {e: {f for f in alphabet if len(f-e) in distances and clean(base,p,e,f)}
            for e in alphabet}


class Buckets:
    """Partition the edges of a bipartite relation by blocks of rows."""

    def __init__(self, rows, neighborhoods, width=None):
        rows = list(rows)
        width = width or max(1,(len(rows).bit_length()-1)//2)
        self.write = defaultdict(list)
        self.read = defaultdict(list)
        self.active = defaultdict(list)
        for start in range(0,len(rows),width):
            block = set(rows[start:start+width])
            by_pattern = defaultdict(list)
            for e, nbr in neighborhoods.items():
                pattern = frozenset(block & nbr)
                if pattern:
                    by_pattern[pattern].append(e)
            for pattern, cols in by_pattern.items():
                # Nonempty patterns of different blocks cannot coincide.
                for f in pattern:
                    self.write[f].append(pattern)
                for e in cols:
                    self.read[e].append(pattern)

    def mark(self, f):
        for key in self.write[f]:
            self.active[key].append(f)

    def ask(self, e):
        return [f for key in self.read[e] for f in self.active[key]]


class CoupleIndex(SectionIndex):
    def extensions(self, e, records):
        return {t for t in subsets(self.points,self.p)
                if all(g in records for g in subsets(e | t,self.p))}

    def fill(self, e, lower, t):
        """Scan t-sets holding the outside points of a known partner."""
        found = set()
        for g in lower:
            fixed = g-e
            if not 0 < len(fixed) < t:
                continue
            for core in subsets(e,self.p-t):
                for tail in subsets(self.points-fixed,t-len(fixed)-1):
                    ridge = core | fixed | tail
                    for v in self.added[ridge]:
                        f = ridge | {v}
                        if len(f-e) == t and self.ok(e | f):
                            found.add(f)
        return found

    def direct(self, e, t):
        found = set()
        for core in subsets(e,self.p-t):
            for tail in subsets(self.points,t-1):
                ridge = core | tail
                for v in self.added[ridge]:
                    f = ridge | {v}
                    if len(f-e) == t and self.ok(e | f):
                        found.add(f)
        return found

    def recover_mask(self, e, neighbors, unit=False):
        # General oracle supplies distance p. Unit load also uses distance p-1.
        start = self.p-1 if unit else self.p
        known = set()
        for t in range(1,start):
            known.update(self.direct(e,t))
        for t in range(start,self.p+1):
            known.update(self.fill(e,known,t))
            known.update(f for f in neighbors if len(f-e) == t)
        return known

    def decode(self, e, mask):
        # This function depends only on the preload, e and the small mask.
        # Recover facets of the external link by extending small seeds.
        records = self.base | {e} | mask
        ok = lambda s: all(f in records for f in subsets(s,self.p))
        points = [v for v in self.vertices-e if ok(e | {v})]
        out = set()
        for k in range(self.k):
            for seed in subsets(points,k):
                a = e | seed
                if ok(a):
                    full = e | {v for v in points if ok(a | {v})}
                    if ok(full):
                        out.add(full)
        return out

    def listed_edits(self, e, identifiers):
        return {f for c in identifiers for f in subsets(c,self.p)
                if f != e and f not in self.base}


class MatchingIndex:
    """Incremental algorithm with a public tuple relation.

    k disjoint rows and k disjoint columns always contain a hit.
    Each point occurs in at most delta tuples on its own side.
    Queries are promised to hit at most budget earlier rows.
    """

    def __init__(self, columns, linked, p, k, delta, chunk, budget=1):
        self.cols = list(columns)
        self.hit = linked
        self.width = k
        self.chunk = chunk
        self.budget = budget
        self.target = (budget+1)*k
        self.limit = self.target*p*delta
        assert len(columns) <= self.limit*chunk and chunk*k <= self.limit
        self.log = []
        self.used = set()
        self.sample = []
        self.cursor = self.done = self.past = 0
        self.survive = {}
        self.phase = 'sample'

    def apply(self, row):
        for q, found in self.survive.items():
            if len(found) <= self.budget and self.hit(row,q):
                found.append(row)

    def mark(self, row):
        self.log.append(row)
        if self.phase == 'sample':
            if len(self.sample)<self.target and not self.used & row:
                self.used.update(row)
                self.sample.append(row)
            if len(self.log)==self.limit:
                assert len(self.sample)==self.target
                self.phase = 'screen'
        elif self.phase == 'screen':
            for q in self.cols[self.cursor:self.cursor+self.chunk]:
                if sum(self.hit(r,q) for r in self.sample) <= self.budget:
                    self.survive[q] = []
            self.cursor += self.chunk
            if self.cursor >= len(self.cols):
                assert len(self.survive) <= self.limit
                self.past = len(self.log)
                self.phase = 'replay'
        else:
            self.apply(row)
            if self.phase == 'replay':
                self.apply(self.log[self.done])
                self.done += 1
                if self.done == self.past:
                    self.phase = 'ready'

    def report(self, col):
        if self.phase == 'ready':
            assert len(self.survive[col]) <= self.budget
            return list(self.survive[col])
        assert len(self.log) <= 4*self.limit
        return [r for r in self.log if self.hit(r,col)]

    def ask(self, col):
        return len(self.report(col))
