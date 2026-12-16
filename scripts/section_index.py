"""Reference algorithms for docs/SECTIONS.md.

Materialize static tables lazily and actual vertex sets instead of addresses.
The weighted decoder can be trained on any explicit list of possible rows.
"""

from collections import defaultdict
from itertools import combinations, product
from math import prod

from fork_index import ForkIndex, subsets


def section(facets, e, depth):
    return frozenset(t for c in facets for i in range(1, depth+1)
                     for t in subsets(c-e, i))


def score(row, weights):
    return sum(prod(weights[x] for x in t) for t in row)


def train(domain, rows):
    """Assign vertex weights while keeping all residual polynomials distinct."""
    rows = list(dict.fromkeys(rows))
    polys = [{t: 1 for t in row} for row in rows]
    weights = {}

    def substitute(poly, v, value):
        out = defaultdict(int)
        for t, a in poly.items():
            out[t-{v}] += a * (value if v in t else 1)
        return {s: a for s, a in out.items() if a}

    bound = len(rows)*(len(rows)-1)//2
    for v in sorted(domain):
        for value in range(bound+1):
            new = [substitute(f, v, value) for f in polys]
            if len(set(frozenset(f.items()) for f in new)) == len(rows):
                weights[v] = value
                polys = new
                break
        else:
            raise AssertionError('all substitutions forbidden')
    table = {score(row, weights): row for row in rows}
    assert len(table) == len(rows)
    return weights, table


def cells(points, known, limit):
    """Minimal uncovered sets, grouped by membership in known facets."""
    groups = defaultdict(set)
    for v in points:
        key = frozenset(i for i, c in enumerate(known) if v not in c)
        if key:
            groups[key].add(v)
    full = set(range(len(known)))
    for t in range(1, min(len(known), limit)+1):
        for keys in combinations(groups, t):
            if set().union(*keys) != full:
                continue
            if any(set().union(*(b for b in keys if b != a)) == full for a in keys):
                continue
            yield sorted((groups[key] for key in keys), key=len)


class SectionIndex(ForkIndex):
    def start(self, e):
        assert e not in self.now
        self.log.append(e)
        self.now.add(e)
        for v in e:
            self.added[e-{v}].add(v)
            assert len(self.added[e-{v}]) <= self.d
        self.points = self.envelope(e)-e

    def from_row(self, e, row):
        """Decode the depth K-1 section with small-seed completion."""
        out = [self.one(e)]
        while len(out) < self.k:
            t = next((t for t in row if all(not t <= c for c in out)), None)
            if t is None:
                break
            out.append(self.one(e | t))
        return out

    def pure(self, e, row):
        """Decode a section at the obstruction bound without probing the graph."""
        domain = set().union(*row)
        def ok(a):
            return all(b in row for i in range(1, min(len(a), self.k, self.p)+1)
                       for b in subsets(a,i))
        out = set()
        for t in range(self.k):
            for seed in subsets(domain, t):
                if not ok(seed):
                    continue
                full = frozenset(v for v in domain if ok(seed | {v}))
                if ok(full):
                    out.add(e | full)
        return out

    def search(self, e, known, limit, width):
        for group in cells(self.points, known, limit):
            t = len(group)
            if t == 1 or t > width:
                return e | frozenset(next(iter(g)) for g in group)
            # This fallback is independent of previous edits given the
            # identifiers of known facets, so the whole loop is prepaid.
            def prepaid(s):
                return all(f == e or f in self.base or any(f <= c for c in known)
                           for f in subsets(s, self.p))
            key = (e, tuple(known), tuple(map(frozenset, group)))
            if key not in self.shortcuts:
                self.shortcuts[key] = next((e | set(a) for a in product(*group)
                                            if prepaid(e | set(a))), None)
            if self.shortcuts[key] is not None:
                return self.shortcuts[key]
            # The only remaining possibility is an earlier edit containing
            # all t points. Omit the most populous class in the product.
            for core in subsets(e, self.p-t):
                for a in product(*group[:-1]):
                    for v in self.added[core | set(a)]:
                        if v in group[-1] and self.ok(e | set(a) | {v}):
                            return e | set(a) | {v}
        return None

    def recover(self, e, width=None):
        out = [self.one(e)]
        while len(out) < self.k:
            seed = self.search(e, out, self.k-1, width or self.p)
            if seed is None:
                break
            out.append(self.one(seed))
        return out

    def count(self, e, top):
        """K=t+1. Only the final comparison reads the raw t-extension count."""
        t = self.k-1
        assert 2 <= t <= self.p
        out = [self.one(e)]
        while len(out) <= t:
            seed = self.search(e, out, t-1, self.p)
            if seed is None:
                if len(out) < t:
                    return len(out)
                covered = set().union(*(set(subsets(c-e, t)) for c in out))
                return t + (len(covered) < top)
            out.append(self.one(seed))
        return len(out)

    def raw(self, e, births, initial=None):
        """Reverse reduction when K=p+1 and d=1. One unknown facet at most."""
        assert self.k == self.p+1 and self.d == 1
        out = [self.one(e)] if initial is None else list(initial)
        while len(out) < births:
            seed = self.search(e, out, self.p-1, self.p)
            if seed is None:
                assert len(out) == self.p
                # This search depends only on the preload and known identifiers.
                seed = next((e | f for f in self.base if not f & e
                             and all(not f <= c for c in out)
                             and all(any(f-{v} <= c for c in out) for v in f)), None)
                if seed is None:
                    return len(set().union(*(set(subsets(c-e,self.p)) for c in out)))+1
            out.append(self.one(seed))
        return len(set().union(*(set(subsets(c-e,self.p)) for c in out)))
