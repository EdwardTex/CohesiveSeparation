"""Insertion-only triangle-creation flag with a known bound on final edge count.

Uses sparse Python dictionaries. For deterministic word-RAM time the proof
in POSITIVE.md uses direct addressing, including polynomial initialization.
"""
from math import isqrt


class TriangleFlag:
    def __init__(self, n, bound, edges=()):
        self.cut = isqrt(bound) + 1
        self.adj = [set() for _ in range(n)]
        self.heavy = set()
        self.common = {}
        for a, b in edges:
            self.adj[a].add(b)
            self.adj[b].add(a)
        for v in range(n):
            if len(self.adj[v]) >= self.cut:
                self._promote(v)

    def _promote(self, v):
        for w in self.heavy:
            self.common[v, w] = self.common[w, v] = any(
                z in self.adj[w] for z in self.adj[v])
        self.heavy.add(v)

    def insert(self, a, b):
        assert a != b and b not in self.adj[a]
        if a in self.heavy and b in self.heavy:
            answer = self.common[a, b]
        else:
            if a in self.heavy:
                a, b = b, a
            answer = any(z in self.adj[b] for z in self.adj[a])
        for x, y in ((a, b), (b, a)):
            if x in self.heavy:
                for w in self.heavy:
                    if y in self.adj[w]:
                        self.common[x, w] = self.common[w, x] = True
        self.adj[a].add(b)
        self.adj[b].add(a)
        for x in (a, b):
            if x not in self.heavy and len(self.adj[x]) >= 2*self.cut:
                self._promote(x)
        return answer
