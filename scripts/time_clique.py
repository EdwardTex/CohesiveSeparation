"""Polynomial-space interval clique enumeration. Times are discrete, starting at 0.

The horizon is [0,H). Each record (u,v,t) has 0 <= u < v < n, 0 <= t < H.
Output intervals use inclusive *contact* endpoints, not window-start indices.
An insertion is an additional previously absent contact, on any pair at any time.
"""
from collections import defaultdict
from itertools import combinations

from enumerate_delta import pairs, prefix


def edge(x, y):
    return (x, y) if x < y else (y, x)


def schedule(ticks, n, p):
    """Geometric amortization on deterministic candidate ticks.

    Each prefix of t ticks has produced at least t/p distinct outputs.
    The whole sequence takes at most p * 2**n ticks.
    """
    streams = [iter(ticks()) for _ in range(n+1)]
    start = [0] + [p << i for i in range(n)]
    stop = [p << i for i in range(n+1)]
    at = [0]*(n+1)
    limit = stop[-1]
    while True:
        for i in reversed(range(n+1)):
            end = min(limit, stop[i], at[i] + 2*p)
            produced = False
            while at[i] < end:
                try:
                    value = next(streams[i])
                except StopIteration:
                    limit = at[i]
                    break
                at[i] += 1
                if at[i] > start[i] and value is not None:
                    produced = True
                    yield value
                    break
            if produced:
                break
        else:
            assert all(x >= min(limit, b) for x, b in zip(at, stop))
            return


class Timeline:
    def __init__(self, n, H, w, g, contacts, insert=None):
        contacts = set(contacts)
        if not 1 <= g <= w <= H or insert in contacts:
            raise ValueError("Invalid window parameters or duplicate insertion")
        self.V, self.w = frozenset(range(n)), w
        self.required = frozenset(insert[:2]) if insert else frozenset()
        rows = contacts | ({insert} if insert else set())
        changes = defaultdict(list)
        for u, v, t in rows:
            if not (0 <= u < v < n and 0 <= t < H):
                raise ValueError("Invalid record")
            for a, d in [(max(0, t-w+1), 1), (min(H-w, t)+1, -1)]:
                changes[a].append(((u, v), d, (u, v, t) == insert))
        self.breaks = sorted({0, H-w+1} | set(changes))
        count, extra = defaultdict(int), 0
        self.layers, self.gaps = [], set()
        for i, a in enumerate(self.breaks[:-1]):
            for e, d, fresh in changes[a]:
                count[e] += d
                extra += d * fresh
            self.layers.append({e for e, c in count.items() if c >= g})
            if insert and extra and count[insert[:2]] == g:
                self.gaps.add(i)
        self.N = len(self.layers)

    def feasible(self, S, i, old):
        return (not (old and i in self.gaps and self.required <= S)
                and all(e in self.layers[i] for e in combinations(sorted(S), 2)))

    def whole(self, S, i, j, old):
        return ((i == 0 or not self.feasible(S, i-1, old)) and
                (j+1 == self.N or not self.feasible(S, j+1, old)))

    def ticks(self):
        req = self.required
        for length in range(self.N, 0, -1):
            for i in range(self.N-length+1):
                j = i+length-1
                if req and not any(i <= t <= j for t in self.gaps):
                    continue
                edges = set.intersection(*self.layers[i:j+1])
                rules = pairs(lambda u, v: edge(u, v) in edges)
                # No vertex outside the common neighborhood can extend a birth.
                domain = self.V if not req else req | {
                    x for x in self.V-req if all(edge(x, y) in edges for y in req)}
                for S in prefix(domain, *rules, required=req):
                    if len(S) >= 2:
                        yield (S, i, j) if self.whole(S, i, j, False) else None

    def solutions(self):
        return schedule(self.ticks, len(self.V), self.N*(self.N+1)//2)

    def unpack(self, S, i, j):
        return S, self.breaks[i], self.breaks[j+1]+self.w-2

    def old_top(self, S, i, j):
        # The parent theorem already guarantees feasibility.
        return (len(S) >= 2 and self.whole(S, i, j, True) and
                all(any(not self.feasible(S | {x}, t, True) for t in range(i, j+1))
                    for x in self.V-S))

    def losses(self, T, i, j):
        for v in self.required:
            S = T-{v}
            if self.old_top(S, i, j):
                yield S, i, j
        first = i
        for end in range(i, j+2):
            if end > j or end in self.gaps:
                if first < end and self.old_top(T, first, end-1):
                    yield T, first, end-1
                first = end+1


def cliques(n, H, w, g, contacts):
    graph = Timeline(n, H, w, g, contacts)
    for item in graph.solutions():
        yield graph.unpack(*item)


def delta(n, H, w, g, contacts, insert, joint=True):
    graph = Timeline(n, H, w, g, contacts, insert)
    for birth in graph.solutions():
        yield '+', graph.unpack(*birth)
        if joint:
            for loss in graph.losses(*birth):
                yield '-', graph.unpack(*loss)
