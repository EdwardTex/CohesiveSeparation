"""Budget one on ordinary graphs with frozen old edge peeling levels.

advance(x, r, z) inserts xz. The post-edit open neighbourhoods of x and
r must coincide. These promises are trusted. Dictionaries stand in for
direct addressing on the fixed vertex set. With order k, supports are
cliques on k+2 vertices. For a strictly increasing mixed score take the
largest extension order in its profile.
"""
from itertools import combinations

from link_index import Names


def square_gain(m, k):
    """Does the second obstruction strictly improve every order 1 through k?"""
    return m >= 3 and k <= m and (m-2)*(m-k) > (k-1)*(k-2)


class FrozenFlag(Names):
    def __init__(self, vertices, edges, order=1):
        if order < 1:
            raise ValueError("positive extension order required")
        super().__init__(vertices)
        adj = {v: set() for v in self.rep}
        for a, b in edges:
            adj[a].add(b)
            adj[b].add(a)
        self.table = {}
        for u in adj:
            for v in adj[u]:
                link = adj[u] & adj[v]
                if any(b not in adj[a] for a, b in combinations(link, 2)):
                    self.table[u, v] = None
                    continue
                outside = adj[v] - link
                early = {p for p in adj if not adj[p].isdisjoint(outside)}
                if not square_gain(len(link), order):
                    self.table[u, v] = early, tuple(link)
                    continue
                base = link | {u, v}
                types = {}
                for y in adj.keys() - base:
                    missing = (base - adj[y]) - {v}
                    if v not in adj[y] and len(missing) == 1 and missing <= link:
                        types[y], = missing
                pair = next(((j, types[b]) for a, j in types.items()
                             for b in adj[a] if b in types and types[b] != j), ())
                if not pair and len(set(types.values())) == 1:
                    pair = (next(iter(types.values())),)
                self.table[u, v] = early, pair

    def advance(self, x, r, z):
        p = self.rep[x]
        entry = self.table[self.rep[r], self.rep[z]]
        super().advance(x, r)
        if entry is None:
            return True
        early, candidates = entry
        return p in early or any(len(self.inverse[d]) > 1 for d in candidates)


class BalancedFlag:
    """Signs are bits. A negative edge changes sheet. Updates are atomic."""
    def __init__(self, vertices, signs, order=1):
        lifts = [(v, s) for v in vertices for s in (0, 1)]
        edges = [((a, s), (b, s ^ sign))
                 for (a, b), sign in signs.items() for s in (0, 1)]
        self.index = FrozenFlag(lifts, edges, order)

    def advance(self, x, r, z, sign):
        Names.advance(self.index, (x, 1), (r, 1))
        return self.index.advance((x, 0), (r, 0), (z, sign))
