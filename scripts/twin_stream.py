"""Certified insertion indices. Python dictionaries model direct-address tables.
Vertices on opposite shores must have disjoint names. Preprocessing and resets
are polynomial. No checks of the promised number of twins on the update path.
"""
from collections import Counter, defaultdict
from itertools import combinations, product

from check_caps import labels, butterflies
from check_pins import intersection_motifs


def survivors(G, motifs, k):
    return {e for e, v in labels(G, motifs(G)).items() if v >= k}


class PairIndex:
    """Both orientations share one index because shore names are disjoint."""

    def __init__(self, N, cap):
        self.N, self.cap = N, cap
        self.tracker = defaultdict(set)
        self.count = {}
        for x in N:
            if len(N[x]) == 2:
                self.tracker[frozenset(N[x])].add(x)
        for pair in self.tracker:
            a, b = pair
            self.count[pair] = min(cap, len(N[a] & N[b]))

    def step(self, x, y, copying, peer):
        # Uses the pre-insertion adjacency lists.
        row = self.N[x]
        if len(row) == 2:
            old = frozenset(row)
            self.tracker[old].remove(x)
            if not self.tracker[old]:
                del self.count[old], self.tracker[old]
        if len(row) == 1:
            key = frozenset((next(iter(row)), y))
            if key not in self.count:
                assert copying == y and peer in row
                self.count[key] = min(self.cap, len(self.N[y])+1)
            else:
                self.count[key] = min(self.cap, self.count[key]+1)
            self.tracker[key].add(x)
        elif len(row) >= 2 and copying == y:
            key = frozenset((y, peer))
            if key in self.count:
                self.count[key] = min(self.cap, self.count[key]+1)


def pattern(N, live, x, y):
    # Include anchors which are already adjacent. There are no inequalities.
    return any(j in N[i] and not all(e in live for e in ((x,j), (i,y), (i,j)))
               for i in N[y] for j in N[x])


class WingIndex:
    """Global on silent histories at k-1, all memberships on all histories at k."""

    def __init__(self, G, k, strong=False):
        self.G, self.k, self.strong = set(G), k, strong
        self.live = survivors(G, butterflies, k)
        N = self.N = defaultdict(set)
        for x, y in G:
            N[x].add(y)
            N[y].add(x)
        self.pairs = PairIndex(N, k+int(strong))
        self.rep = {v:v for v in N}
        if not strong:
            self.bad = {(x,y) for x,y in product({a for a,_ in G}, {b for _,b in G})
                        if pattern(N, self.live, x, y)}

    def insert(self, edge, x, r):
        row, col = edge
        y = col if row == x else row
        pair = self.pairs
        N = self.N
        new_live = False
        gain = False
        if len(N[x]) == 1:
            j = next(iter(N[x]))
            key = frozenset((j, y))
            gain = new_live = pair.count[key] >= self.k
            if self.strong:
                assert gain
                old = [x]
                if pair.count[key] == self.k:
                    old.extend(pair.tracker[key])
                    assert len(old) == self.k+1
                for a in old:
                    for b in (j, y):
                        self.live.add((a,b) if x == row else (b,a))
        elif len(N[x]) >= 2:
            new_live = True
            if not self.strong:
                gain = (self.rep.get(row,row), self.rep.get(col,col)) in self.bad
        self.G.add(edge)
        if gain and not self.strong:
            self.__init__(self.G, self.k)
            return True
        pair.step(row, col, x, r)
        pair.step(col, row, x, r)
        N[x].add(y)
        N[y].add(x)
        if new_live:
            self.live.add(edge)
        self.rep[x] = self.rep.get(r,r)
        return gain


def rooted(G, live):
    """Return (common point, participating edge) for the three-record test."""
    incident = defaultdict(set)
    for e in G:
        for x in e:
            incident[x].add(e)
    for x, star in incident.items():
        for triple in combinations(star, 3):
            if all(e in live for e in triple):
                continue
            if sum(bool(a & b - {x}) for a,b in combinations(triple, 2)) == 2:
                for e in triple:
                    yield x,e


class IntersectionIndex:
    def __init__(self, G, k):
        self.G, self.k = set(G), k
        self.live = survivors(G, intersection_motifs, k)
        self.degree = Counter(x for e in self.live for x in e)
        self.bad = set(rooted(G, self.live))
        self.rep = {x:x for e in G for x in e}

    def key(self, e):
        return frozenset(self.rep.get(i,i) for i in e)

    def insert(self, e, x, r):
        old = e - {x} | {r}
        bit = old in self.live
        danger = (self.rep[r], self.key(old)) in self.bad
        gain = danger or self.degree[r] > self.degree[x]+bit
        self.G.add(e)
        if gain:
            self.__init__(self.G, self.k)
        else:
            self.rep[x] = self.rep[r]
            if bit:
                self.live.add(e)
                self.degree.update(e)
        return gain


class CopyIndex:
    """When clean bits freeze even on positive steps, only original bits are needed."""

    def __init__(self, live):
        self.live, self.rep = live, {}

    def insert(self, x, r):
        self.rep[x] = self.rep.get(r,r)

    def contains(self, e):
        return frozenset(self.rep.get(i,i) for i in e) in self.live
