"""Insertion-only simplex links in docs/RIDGE-STREAM.md.

RidgeIndex does not need a birth promise. Its output is the set of
one-point extensions. Under B=1 it gives the entire unique birth.
PreloadIndex implements the incidence-sensitive alternative.
"""

from collections import defaultdict
from itertools import combinations, product
from math import isqrt


def parts(edge):
    for x in edge:
        yield edge - {x}, x


def keys(ridges, r, p):
    # Two distinct codimension-one faces of a p-set determine it.
    for q in ridges:
        e = r | q
        if len(e) == p and all(a in ridges for a, _ in parts(e)):
            yield e


class RidgeIndex:
    def __init__(self, p, base, size):
        self.p = p
        self.bound = isqrt(size-1)+1
        self.arms = defaultdict(set)
        for e in base:
            for r, w in parts(e):
                self.arms[r].add(w)
        self.heavy = {r for r in self.arms if len(self.arms[r]) >= self.bound}
        targets = {e for r in self.heavy for e in keys(self.heavy, r, p)}
        self.cache = {e: self.scan(e) for e in targets}
        self.promotions = 0

    def fits(self, e, w):
        return w not in e and all(w in self.arms[r] for r, _ in parts(e))

    def scan(self, e):
        arm = min((self.arms[r] for r, _ in parts(e)), key=len)
        return {w for w in arm if self.fits(e, w)}

    def link(self, e):
        return self.cache[e].copy() if e in self.cache else self.scan(e)

    def insert(self, f):
        for r, w in parts(f):
            assert w not in self.arms[r]
            self.arms[r].add(w)
        for r, w in parts(f):
            if r in self.heavy:
                for e in keys(self.heavy, r, self.p):
                    if self.fits(e, w):
                        self.cache[e].add(w)
        for r, _ in parts(f):
            if r not in self.heavy and len(self.arms[r]) >= 2*self.bound:
                self.heavy.add(r)
                self.promotions += 1
                for e in keys(self.heavy, r, self.p):
                    if e not in self.cache:
                        self.cache[e] = self.scan(e)
        return self.link(f)


class PreloadIndex:
    """Precompute for known public keys, or supply all possible keys.

    Positive flags and exact lists are different interfaces. The positive
    method does not consult any online lists. Cap the initial table if
    enforcing an explicit maximum length (unused keys can overflow).
    """
    def __init__(self, base, targets, vertices):
        self.base = set(base)
        self.static = {e: {w for w in vertices-e
                           if all(r | {w} in base for r, _ in parts(e))}
                       for e in targets}
        self.added = defaultdict(set)
        self.seen = set()

    def mark_only(self, e):
        self.seen.update(e)
        self.seen.update(self.static[e])

    def insert(self, f):
        self.mark_only(f)
        for r, w in parts(f):
            self.added[r].add(w)
        out = self.static[f].copy()
        for arm, _ in parts(f):
            for w in self.added[arm] - f:
                if all(w in self.added[r] or r | {w} in self.base for r, _ in parts(f)):
                    out.add(w)
        return out


class MixedIndex(PreloadIndex):
    """Reach any extension beyond preload along one earlier insertion.

    Only charge the shortest list for each of the p possible positions.
    """

    def __init__(self, base, targets, vertices):
        super().__init__(base, targets, vertices)
        self.full = defaultdict(set)
        self.work = 0
        for f in base:
            for r, v in parts(f):
                self.full[r].add(v)

    def insert(self, f):
        self.mark_only(f)
        ridges = [r for r, _ in parts(f)]
        out = self.static[f].copy()
        for r in ridges:
            scan = min([self.added[r]]+[self.full[q] for q in ridges if q != r],
                       key=len)
            self.work += len(scan)
            for w in scan:
                if w not in f and w in self.added[r] and all(w in self.full[q] for q in ridges):
                    out.add(w)
        for r, w in parts(f):
            self.added[r].add(w)
            self.full[r].add(w)
        return out


def lift(matrix, p, width=1, protect=True):
    """One matrix, width**(p-1) independent contexts. Size O_p(n² width**(p-2))."""
    n = len(matrix)
    assert n and 1 <= width <= n and p >= 2 and all(len(r) == n for r in matrix)
    vertices = set()

    def group(count):
        result = list(range(len(vertices), len(vertices)+count))
        vertices.update(result)
        return result

    axes = [group(width) for _ in range(p-1)]
    rows, cols, aux = (group(n) for _ in range(3))
    contexts = [frozenset(t) for t in product(*axes)]
    writes = [[a | {i} for i in rows] for a in contexts]
    probes = [[a | {j} for j in cols] for a in contexts]
    edges = {a | {t} for t in aux for a in contexts}
    short = {a-{b} for a in contexts for b in a}
    for i, w in enumerate(rows):
        others = [aux[i]] + [j for j, bit in zip(cols, matrix[i]) if bit]
        edges.update(b | {w, z} for z in others for b in short)

    def guard(shared, size):
        groups = [g+group(size-len(g)) for g in shared]
        groups.extend(group(size) for _ in range(p+1-len(groups)))
        for chosen in combinations(groups, p):
            edges.update(map(frozenset, product(*chosen)))

    if protect:
        for e in edges.copy():
            whole = e | set(group(1))
            edges.update(r for r, _ in parts(whole))
        colors = axes+[rows, cols+aux]
        if p > 2:
            buckets = [[g[i:i+width] for i in range(0, len(g), width)] for g in colors]
            for sub in combinations(buckets, p-1):
                for head in product(*sub):
                    guard(head, width)
        m = width
        while m**(p-1) < (n+1)*width**(p-2):
            m += 1
        for g in colors:
            for i in range(0, len(g), m):
                guard([g[i:i+m]], m)
    return vertices, edges, writes, probes, aux, rows
