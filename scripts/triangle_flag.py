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
        self.counts = {}
        self.common = {}
        for a, b in edges:
            self.adj[a].add(b)
            self.adj[b].add(a)
        for v in range(n):
            if len(self.adj[v]) >= self.cut:
                self._promote(v)

    def _promote(self, v):
        for w in self.heavy:
            self.counts[v, w] = self.counts[w, v] = sum(
                z in self.adj[w] for z in self.adj[v])
            self.common[v, w] = self.common[w, v] = bool(self.counts[v, w])
        self.heavy.add(v)

    def insert(self, a, b):
        return self.insert_count(a, b) > 0

    def insert_count(self, a, b):
        """Return the exact number of triangles created by this insertion."""

        assert a != b and b not in self.adj[a]
        if a in self.heavy and b in self.heavy:
            answer = self.counts[a, b]
        else:
            if a in self.heavy:
                a, b = b, a
            answer = sum(z in self.adj[b] for z in self.adj[a])
        for x, y in ((a, b), (b, a)):
            if x in self.heavy:
                for w in self.heavy:
                    if y in self.adj[w]:
                        self.counts[x, w] += 1
                        self.counts[w, x] += 1
                        self.common[x, w] = self.common[w, x] = True
        self.adj[a].add(b)
        self.adj[b].add(a)
        for x in (a, b):
            if x not in self.heavy and len(self.adj[x]) >= 2*self.cut:
                self._promote(x)
        return answer
