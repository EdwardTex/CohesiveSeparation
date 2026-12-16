"""Reference reductions for docs/WINDOWS.md.

The tests provide finite candidate families or all masks on tiny hosts.
Direct-address tables are constructed on demand. Only observed local records,
the preload and oracle answers may be used to locate an escaping seed.
"""

from itertools import combinations
from fork_index import subsets
from couple_index import CoupleIndex


def project(facets, keep):
    traces = {c & keep for c in facets}
    return {t for t in traces if not any(t < u for u in traces)}


def restrict(poly, v, bit):
    """Substitute a bit in the Boolean multilinear coefficient set."""
    out = set()
    for term in poly:
        if bit or v not in term:
            out.symmetric_difference_update([term-{v}])
    return frozenset(out)


def design(vertices, jobs):
    """Hit all nonzero GF(2) polynomials using a common list of point sets."""
    jobs = set(jobs)
    assert all(jobs)
    while jobs:
        start = len(jobs)
        live = [(j,j,1) for j in jobs]
        kept = set()
        for v in sorted(vertices):
            branches = [[],[]]
            for j,poly,w in live:
                left,right = (restrict(poly,v,b) for b in (0,1))
                assert left or right
                if left:
                    branches[0].append((j,left,w if right else 2*w))
                if right:
                    branches[1].append((j,right,w if left else 2*w))
            bit = int(sum(r[2] for r in branches[1]) > sum(r[2] for r in branches[0]))
            if bit:
                kept.add(v)
            live = branches[bit]
        assert sum(w for _,_,w in live) >= start
        for j,poly,w in live:
            assert poly == {frozenset()} and w <= 2**max(map(len,j))
            jobs.remove(j)
        yield frozenset(kept)


def separate(vertices, cases):
    """Realize all supplied (included, excluded) pairs by one common design."""
    def poly(yes, no):
        assert not yes & no
        return frozenset(yes | t for i in range(len(no)+1) for t in subsets(no,i))
    return list(design(vertices,(poly(a,b) for a,b in cases)))


def code(vertices, rows):
    """A row consists of extension sets of the selected orders, grouped by trigger."""
    jobs = {frozenset(e | t for t in a ^ b)
            for e,family in rows.items() for a,b in combinations(set(family),2)}
    tests = list(design(vertices,jobs))
    table = {}
    for e,family in rows.items():
        for row in family:
            reply = tuple(int(e <= w) * (sum(t <= w for t in row) % 2) for w in tests)
            assert table.setdefault((e,reply),row) == row
    return tests,table


class WindowIndex(CoupleIndex):
    def from_counts(self, e, tests, counts):
        # All masks containing the chosen set must preserve the full count.
        total = max(counts)
        bad = [w for w,c in zip(tests,counts) if e <= w and c < total]
        s = self.select(e,bad)
        return s,self.from_set(e,s,total)

    def select(self,e,bad):
        return next(e | t for i in range(min(len(self.vertices-e),self.k**2)+1)
                 for t in subsets(sorted(self.vertices-e),i)
                 if not any(t <= w for w in bad))

    def inside(self,e,s):
        return frozenset(f for f in subsets(s,self.p)
                         if f in self.now and f != e and f not in self.base)

    def from_set(self, e, s, total):
        mask = self.inside(e,s)
        out = [self.one(e)]
        while len(out)<total:
            seed = self.escape(e,out,mask)
            assert seed is not None
            out.append(self.one(seed))
        return out

    def from_row(self, e, row):
        if self.k == 1:
            return [self.one(e)]
        depth = min(self.p,self.k-1)
        full = row | {frozenset({v}) for v in self.points}
        if depth == self.p:
            mask = {e} | {f for t in full for f in subsets(e | t,self.p)
                          if f not in self.base}
            return list(self.decode(e,mask))
        return super().from_row(e,full)

    def lower_orders(self,e,depth):
        # Direct enumeration of shorter orders is a semantic reference
        # for the tabulation using the repair table of previous edits.
        partners = {f for f in self.log if f != e and len(f-e)<=depth and self.ok(e|f)}
        available = self.base | partners | {e}
        return {t for i in range(1,depth+1) for t in subsets(self.vertices-e,i)
                if all(f in available for f in subsets(e|t,self.p))}

    def from_last_order(self,e,last):
        low = self.lower_orders(e,min(self.p,self.k-1)-1)
        return self.from_row(e,last|low)

    def from_threshold(self,e,tests,reached):
        assert 3 <= self.k <= self.p+1
        low = self.lower_orders(e,self.k-2)
        out = [self.one(e)]
        while len(out) < self.k-1:
            seed = next((e|t for t in low if all(not t<=c for c in out)),None)
            if seed is None:
                return out
            out.append(self.one(seed))
        if not any(reached):
            return out
        bad = [w for w,hit in zip(tests,reached) if e<=w and not hit]
        s = self.select(e,bad)
        mask = self.inside(e,s)
        seed = self.escape(e,out,mask)
        assert seed is not None
        return out+[self.one(seed)]
