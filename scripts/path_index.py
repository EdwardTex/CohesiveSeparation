"""Dyadic predecessor family for frozen ranks. The index is for this
family only. Number tree nodes from 1, with children 2i, 2i+1.
Use a pair of leaves per point. All interval marks precede the probes.
"""
from itertools import combinations, product


def segments(size, keys):
    """Half-open red predecessor runs, split into canonical dyadic nodes."""
    assert size > 0 and not size & (size-1)
    for i, (x, red) in enumerate(keys):
        y = keys[i+1][0] if i+1 < len(keys) else size
        assert 0 <= x < y <= size
        if red:
            a, b = x+size, y+size
            while a < b:
                if a % 2:
                    yield a
                    a += 1
                if b % 2:
                    b -= 1
                    yield b
                a //= 2
                b //= 2


class Predecessor:
    """Insertion-only van Emde Boas tree with an inclusive predecessor."""
    def __init__(self, bits):
        self.low = bits//2
        self.mask = (1 << self.low)-1
        self.first = self.last = None
        if bits > 1:
            self.summary = Predecessor(bits-self.low)
            self.parts = [Predecessor(self.low) for _ in range(1 << (bits-self.low))]

    def insert(self, x):
        if self.first is None:
            self.first = self.last = x
            return
        if x == self.first or x == self.last:
            return
        if x < self.first:
            self.first, x = x, self.first
        self.last = max(self.last, x)
        if self.low:
            i = x >> self.low
            if self.parts[i].first is None:
                self.summary.insert(i)
            self.parts[i].insert(x & self.mask)

    def pred(self, x):
        if self.first is None or x < self.first:
            return None
        if x >= self.last:
            return self.last
        if not self.low:
            return self.first
        i, j = x >> self.low, x & self.mask
        part = self.parts[i]
        if part.first is not None and j >= part.first:
            return (i << self.low) + part.pred(j)
        i = self.summary.pred(i-1)
        if i is None:
            return self.first
        return (i << self.low) + self.parts[i].last


class PathIndex:
    def __init__(self, size, q):
        assert size > 0 and not size & (size-1) and q >= 1
        self.size = size
        self.q = q
        self.left = Predecessor(size.bit_length()-1)
        self.end = [0]*size
        self.copies = [1]*(2*size)

    def advance(self, node):
        """Return the birth test for one physical spoke insertion."""
        if node < 2*self.size:
            self.copies[node] += 1
            if self.copies[node] == max(2, self.q):
                scale = 2*self.size >> node.bit_length()
                x = (node*scale) - self.size
                self.left.insert(x)
                self.end[x] = x+scale
            return True
        x = (node-2*self.size)//2
        l = self.left.pred(x)
        return l is not None and x < self.end[l]


def shield(groups, width, public, degree, edges, fresh):
    """Attach a complete multipartite graph meeting the public independent group."""
    special = fresh(width)
    fronts = [fresh(width) for _ in range(degree)]
    for a, b in combinations([special + public]+fronts, 2):
        edges.update(product(a, b))
    groups.extend([special]+fronts)
    return special, sum(fronts, [])


class PathHost:
    """Construct the hub neighbourhood, then optionally seal the exterior."""
    def __init__(self, size, q, exterior=True):
        assert size > 0 and not size & (size-1) and q >= 1
        self.h = 0
        self.size = size
        self.width = b = max(q, 2)
        self.total = 1

        def fresh(n):
            a = self.total
            self.total += n
            return list(range(a, self.total))

        self.tree = {i: fresh(b if i < 2*size else 2) for i in range(1, 4*size)}
        groups = list(self.tree.values())
        edges = set()
        for i, copies in self.tree.items():
            j = i//2
            while j:
                edges.update(product(copies, self.tree[j]))
                j //= 2
        self.active = {a[0] for a in groups}
        self.tails, self.fronts, self.clique = set(), set(), set()
        if q >= 2:
            # K only needs to dominate the residual tree degree of each row.
            K = self.K = max(sum(1 for e in edges if x[0] in e)
                             for i, x in self.tree.items() if i < 2*size)
            for i in range(1, 2*size):
                tail, front = shield(groups, b, self.tree[i], K, edges, fresh)
                self.tails.update(tail)
                self.fronts.update(front)
            # The same clique can serve all independent leaves.
            self.clique = set(fresh(b*K))
            groups.extend([x] for x in self.clique)
            edges.update(combinations(self.clique, 2))
            for i in range(2*size, 4*size):
                edges.update(product(self.tree[i], self.clique))
            self.active.update(self.tails | self.fronts | self.clique)
        edges.update(product([0], self.active))
        self.base = set(range(1, self.total))
        if exterior:
            # No edge to h. Every h-free original face extends into the spare clique.
            spare = fresh(len(self.base)+1)
            edges.update(combinations(spare, 2))
            edges.update(product(spare, self.base))
            groups.extend([v] for v in [0]+spare)
            self.outer = self.total
            self.late, self.early = set(), set()
            for group in groups.copy():
                tail, front = shield(groups, b, group, self.outer, edges, fresh)
                self.early.update(tail)
                self.late.update(front)
        self.edges = {tuple(sorted(e)) for e in edges}

    def updates(self, keys, probes):
        for i in segments(self.size, keys):
            for x in self.tree[i][1:]:
                yield i, x, self.tree[i][0]
        for x in probes:
            i = 2*self.size+2*x
            yield i, self.tree[i][1], self.tree[i][0]
