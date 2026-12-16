"""Post-insertion twin indices for maximal faces on a fixed vertex domain.

The model is supplied by the initial records (seeds) and a hereditary
feasibility predicate. Calls to advance trust the twin promise. Dictionary
and set operations illustrate direct addressing and doubly linked buckets.
"""
from collections import Counter, deque
from itertools import combinations, islice

from constant_cap import extend
from enumerate_delta import pairs, prefix
from net_cap import Overflow


def subsets(S):
    for i in range(len(S)+1):
        yield from map(frozenset, combinations(S, i))


class Names:
    def __init__(self, vertices):
        self.rep = {i:i for i in vertices}
        self.inverse = {i:{} for i in vertices}
        for i in self.rep:
            self.inverse[i][i] = None

    def advance(self, x, r):
        old = self.rep[x]
        del self.inverse[old][x]
        self.rep[x] = self.rep[r]
        self.inverse[self.rep[x]][x] = None

    def image(self, S):
        return frozenset(self.rep[i] for i in S)


def weighted(cap, terms, buckets):
    if terms is None:
        return cap+1
    total = 0
    for term in terms:
        prod = 1
        for y in term:
            # A later factor may still be zero.
            prod = min(cap+1, prod*len(buckets[y]))
        total += prod
        if total > cap:
            return cap+1
    return total


def too_many(names, cap):
    """Test names > 2^cap (1 + 2^(2^cap)), without huge shifts."""
    if cap >= names.bit_length():
        return False
    stamps = 1 << cap
    if stamps >= names.bit_length():
        return False
    return names > stamps*(1+(1 << stamps))


class LinkIndex(Names):
    """Universal fixed-budget index for links with two other twins.

    A table for every possible missing set is only practical on small
    examples. The flag-link implementation below avoids this dependence.
    """
    def __init__(self, vertices, seeds, ok, cap):
        super().__init__(vertices)
        self.cap = cap
        self.tables = {}
        for A in seeds:
            X = {i for i in vertices-A if ok(A | {i})}
            rows = {i:frozenset(j for j in X if ok(A | {i,j})) for i in X}
            mult = Counter(rows.values())
            keys = frozenset(i for i in X if mult[rows[i]] == 1)
            # 2^q moved codes plus 2^q * 2^(2^q) stationary codes.
            if too_many(len(keys),cap):
                self.tables[A] = None
                continue
            masks = {}
            for absent in subsets(keys):
                try:
                    facets = extend((X-absent) | A, ok, A, cap)
                    masks[absent] = [C & keys for C in facets]
                except Overflow:
                    masks[absent] = None
            self.tables[A] = keys,masks

    def query(self, seed):
        entry = self.tables[self.image(seed)]
        if entry is None:
            return self.cap+1
        keys,masks = entry
        absent = frozenset(y for y in keys if not self.inverse[y])
        return weighted(self.cap, masks[absent], self.inverse)


def peel(C, facets):
    """At most one payment per competing maximal face."""
    R = set(C)
    while True:
        for D in facets:
            if len(R-D) == 1:
                R.intersection_update(D)
                break
        else:
            return C-R


class CliqueIndex(Names):
    """Ordinary clique version. Two other twins. Polynomial cap allowed."""

    def __init__(self, vertices, edges, cap):
        super().__init__(vertices)
        self.cap = cap
        self.tables = {}
        rules = pairs(lambda i,j: frozenset((i,j)) in edges)
        for E in edges:
            faces = [C-E for C in islice(prefix(vertices,*rules,required=E),cap+1)]
            self.tables[E] = None if len(faces)>cap else [peel(C,faces) for C in faces]

    def query(self, seed):
        return weighted(self.cap,self.tables[self.image(seed)],self.inverse)


def release(ticks, rate):
    """A tick either emits a candidate or accounts for one bounded unit of work."""
    queue = deque()
    for j,item in enumerate(ticks,1):
        if item is not None:
            queue.append(item)
        if j % rate == 0:
            assert queue
            yield queue.popleft()
    yield from queue


class HeightIndex(Names):
    """One peer, bounded maximal size. Seed size at least two.

    The old shadow test requires access to the pre-update names. Enumerate
    before the next insertion. The DFS stack is bounded by height.
    """

    def __init__(self, vertices, ok, arity, height):
        super().__init__(vertices)
        self.height = height
        self.extensions = {}
        for size in range(arity-1,height+1):
            for S in map(frozenset,combinations(vertices,size)):
                if ok(S):
                    self.extensions[S] = {z:None for z in vertices-S if ok(S | {z})}
        self.seen = {}

    def expand(self, S):
        base = self.extensions[self.image(S)]

        def ticks():
            yield from base
            for y in base:
                yield None
                for z in self.inverse[y]:
                    yield None if z in base else z

        yield from release(ticks(),6)

    def joint(self, E, x, r):
        from math import factorial
        old = self.rep[x]
        self.advance(x,r)
        stamp = object()

        def visit(S):
            yield None
            leaf = True
            for z in self.expand(S):
                leaf = False
                assert len(S)<self.height
                yield from visit(S | {z})
                yield None
            if leaf and self.seen.get(S) is not stamp:
                self.seen[S] = stamp
                yield '+',S
                for z in E:
                    T = S-{z}
                    key = frozenset(old if i==x else self.rep[i] for i in T)
                    if len(key)!=len(T) or not self.extensions[key]:
                        yield '-',T

        yield from release(visit(E),8*(self.height+1)*(factorial(self.height)+1))
