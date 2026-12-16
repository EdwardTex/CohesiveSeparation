"""Online local biclique gains. Promises and proofs in docs/SPARSE-STREAM.md.

ThreeIndex uses plain preloaded intersections. MaskIndex also supports
larger fixed birth budgets and bounded edit degrees, with no freezing
requirement. All three indexes assume zero losses. Hash tables model RAM arrays.
"""

from collections import Counter, defaultdict
from itertools import combinations, product


def adjacency(edges):
    left, right = defaultdict(set), defaultdict(set)
    for x,y in edges:
        left[x].add(y)
        right[y].add(x)
    return left, right


class SignIndex:
    """Positivity on lossless histories, with no edit or birth cap."""

    def __init__(self, edges, size, t):
        assert 1 <= t <= size
        self.base = adjacency(edges)
        cutoff = (size + t - 1) // t
        self.heavy = tuple({x for x in adj if len(adj[x]) > cutoff}
                           for adj in self.base)
        self.touched = (set(), set())
        self.marked = (set(), set())

    def insert(self, x, y):
        for side, point in enumerate((x, y)):
            if point in self.touched[side]:
                continue
            self.touched[side].add(point)
            if point not in self.heavy[side]:
                self.marked[1-side].update(self.base[side][point])

    def positive(self, side, point):
        return (point in self.touched[side] or point in self.marked[side] or
                any(w in self.touched[1-side] and w in self.base[side][point]
                    for w in self.heavy[1-side]))


class Prefix:
    """Each record in the log is (row, column); times are one-based."""

    def __init__(self, edges, threshold):
        self.base = adjacency(edges)
        self.edits = (defaultdict(list), defaultdict(list))
        self.log = []
        self.total = (Counter(), Counter())
        self.threshold = threshold

    def added(self, side, x, step):
        for i,y in self.edits[side][x]:
            if i < step:
                yield y

    def neighbours(self, side, x, step):
        yield from self.base[side][x]
        yield from self.added(side,x,step)

    def adjacent(self, side, x, y, step):
        return y in self.base[side][x] or y in self.added(side,x,step)

    def insert(self,x,y):
        step = len(self.log)+1
        assert not self.adjacent(0,x,y,step)
        self.log.append((x,y))
        for d,(a,b) in enumerate(((x,y),(y,x))):
            self.edits[d][a].append((step,b))
        self.pending(step)
        if step == self.threshold+1:
            for i in range(1,step):
                self.flush(i)
        if step > self.threshold:
            self.flush(step)

    def pending(self,step):
        pass


class ThreeIndex(Prefix):
    """At most three births and both endpoint stars extreme when nontrivial."""

    def __init__(self, edges, threshold):
        super().__init__(edges,threshold)
        self.shared = tuple({(x,y) for x in adj for y in adj if adj[x] & adj[y]}
                            for adj in self.base)
        self.initial_path = {(x,y) for x in self.base[0] for y in self.base[1]
                             if any((x,i) in self.shared[0] for i in self.base[1][y])}

    def common(self,d,x,i,step):
        return ((x,i) in self.shared[d] or
                any(self.adjacent(d,i,v,step) for v in self.added(d,x,step)) or
                any(self.adjacent(d,x,v,step) for v in self.added(d,i,step)))

    def both(self,x,y,step):
        return all(self.base[d][v] or any(True for _ in self.added(d,v,step))
                   for d,v in enumerate((x,y)))

    def endpoint(self,step):
        x,y = self.log[step-1]
        if not self.both(x,y,step):
            return 1
        if (x,y) in self.initial_path:
            return 3
        for d,(u,v) in enumerate(((x,y),(y,x))):
            if any(self.common(d,u,i,step) for i in self.added(1-d,v,step)):
                return 3
        for t in range(step-1):
            i,j = self.log[t]
            if self.adjacent(0,x,j,step) and self.adjacent(1,y,i,step):
                return 3
        return 2

    def flush(self,step):
        x,y = self.log[step-1]
        middle = False
        for d,(u,v) in enumerate(((x,y),(y,x))):
            for w in self.neighbours(d,u,step):
                cross = self.common(1-d,v,w,step)
                self.total[1-d][w] += 1 + cross
                middle |= cross
        b = 1 + self.both(x,y,step) + middle
        self.total[0][x] += b
        self.total[1][y] += b

    def delta(self,d,v):
        if len(self.log) > self.threshold:
            return self.total[d][v]
        count = 0
        for step,e in enumerate(self.log,1):
            if e[d] == v:
                count += self.endpoint(step)
            elif self.adjacent(d,v,e[1-d],step):
                count += 1 + self.common(d,v,e[d],step)
        return count


def closures(edges, x, y):
    """Static small-table specification with edit (x,y) still missing."""
    left, right = adjacency(edges)
    intents = {frozenset(left[x])}
    for i in right[y]:
        intents |= {b & left[i] for b in intents}
    return [(frozenset(i for i in right[y] if b <= left[i]) | {x}, b | {y})
            for b in intents]


class MaskIndex(Prefix):
    """Explicit small-instance table for the general upper bound.

    Only tiny instances should materialize all masks. Oversized intent
    lattices are cut off as soon as they exceed the promised budget.
    """

    def __init__(self, edges, rows, cols, threshold, degree, budget):
        super().__init__(edges,threshold)
        self.table, self.descriptors = {}, {}
        holes = set(product(rows,cols))-set(edges)
        bound = 2*degree + budget*(2*degree)**2*budget.bit_length()
        for x,y in holes:
            for k in range(min(len(holes)-1,bound)+1):
                for mask in combinations(holes-{(x,y)},k):
                    ids = frozenset(mask)
                    left,right = adjacency(edges | ids)
                    intents = {frozenset(left[x])}
                    for i in right[y]:
                        intents |= {b & left[i] for b in intents}
                        if len(intents)>budget:
                            break
                    if len(intents)<=budget:
                        self.table[x,y,ids] = closures(edges | ids,x,y)

    def lookup(self,step,short):
        x,y = self.log[step-1]
        mask = {(x,j) for j in self.added(0,x,step)}
        mask.update((i,y) for i in self.added(1,y,step))
        if short:
            for i,j in self.log[:step-1]:
                if self.adjacent(0,x,j,step) and self.adjacent(1,y,i,step):
                    mask.add((i,j))
        else:
            for i in self.neighbours(1,y,step):
                for j in self.added(0,i,step):
                    if self.adjacent(0,x,j,step):
                        mask.add((i,j))
        return self.table[x,y,frozenset(mask)]

    def pending(self,step):
        if step <= self.threshold:
            self.descriptors[step] = self.lookup(step,True)

    def flush(self,step):
        table = self.descriptors.pop(step,None)
        if table is None:
            table = self.lookup(step,False)
        for pair in table:
            for d,shore in enumerate(pair):
                self.total[d].update(shore)

    def delta(self,d,v):
        return self.total[d][v] + sum(v in ab[d] for table in self.descriptors.values()
                                     for ab in table)
