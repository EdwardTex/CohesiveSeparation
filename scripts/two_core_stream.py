"""Two-core tests on a simple host. The algorithms also work on a bipartite host."""
from collections import deque


def initial(n, edges):
    adj = [set() for _ in range(n)]
    for x, y in edges:
        assert x != y and y not in adj[x]
        adj[x].add(y)
        adj[y].add(x)
    degree = list(map(len, adj))
    live = set(range(n))
    queue = deque(x for x in live if degree[x] < 2)
    while queue:
        x = queue.popleft()
        live.remove(x)
        for y in adj[x] & live:
            degree[y] -= 1
            if degree[y] == 1:
                queue.append(y)
    return adj, live


def collapse(adj, live):
    n = len(adj)
    forest = [set() for _ in range(n+1)]
    for x in range(n):
        if x not in live:
            for y in adj[x]:
                z = n if y in live else y
                forest[x].add(z)
                forest[z].add(x)
    return forest


class Detector:
    """Union by size reference version for an all-negative prefix, no peer needed."""
    def __init__(self, n, edges):
        self.adj, self.live = initial(n, edges)
        self.parent = list(range(n+1))
        self.size = [1]*(n+1)
        for x, row in enumerate(collapse(self.adj, self.live)):
            for y in row:
                if x < y:
                    assert self.join(x, y)

    def find(self, x):
        while self.parent[x] != x:
            x = self.parent[x]
        return x

    def join(self, x, y):
        x, y = self.find(x), self.find(y)
        if x == y:
            return False
        if self.size[x] < self.size[y]:
            x, y = y, x
        self.size[x] += self.size[y]
        self.parent[y] = x
        return True

    def insert(self, x, y):
        assert x != y and y not in self.adj[x]
        self.adj[x].add(y)
        self.adj[y].add(x)
        n = len(self.adj)
        if x in self.live and y in self.live:
            return False
        if self.join(n if x in self.live else x, n if y in self.live else y):
            return False
        self.__init__(n, ((a, b) for a, row in enumerate(self.adj) for b in row if a < b))
        return True


class Subtree:
    """Replaceable mark/contains interface. Here a segment tree costs O(log n)."""
    def __init__(self, n):
        self.n = n
        self.bits = [False]*(2*n)

    def mark(self, i):
        i += self.n
        while i and not self.bits[i]:
            self.bits[i] = True
            i //= 2

    def contains(self, lo, hi):
        lo += self.n
        hi += self.n
        while lo < hi:
            if lo % 2:
                if self.bits[lo]:
                    return True
                lo += 1
            if hi % 2:
                hi -= 1
                if self.bits[hi]:
                    return True
            lo //= 2
            hi //= 2
        return False


class Hull:
    """One peer. Use only two endpoint marks per cycle insertion."""
    def __init__(self, n, edges):
        self.adj, self.live = initial(n, edges)
        self.n = n
        self.point = [n if i in self.live else i for i in range(n)]
        self.initially_empty = {i for i, row in enumerate(self.adj) if not row}
        forest = collapse(self.adj, self.live)
        self.root, self.lo, self.hi = {}, {}, {}
        parent = {}
        for i in reversed(range(n+1)):
            if i in parent:
                continue
            stack = [(i, None)]
            while stack:
                v, p = stack.pop()
                if v in parent:
                    self.hi[v] = len(self.lo)
                    continue
                self.root[v] = i
                self.lo[v] = len(self.lo)
                parent[v] = p
                stack.append((v, p))
                stack.extend((w, v) for w in forest[v] if w != p)
        # A hull point must have a mark below it and either be marked
        # or have marks on two different sides. The LCA of all marks
        # can be maintained with one LCA operation per insertion.
        self.lca = {}
        order = sorted(parent, key=self.lo.get)
        for x in order:
            for y in order:
                if self.root[x] == self.root[y]:
                    self.lca[x, y] = x if self.under(x, y) else self.lca[parent[x], y]
        self.parent = parent
        self.tree = Subtree(n+1)
        self.top = {}
        self.mark(n)

    def under(self, x, y):
        return self.lo[x] <= self.lo[y] < self.hi[x]

    def mark(self, x):
        self.tree.mark(self.lo[x])
        r = self.root[x]
        self.top[r] = self.lca[x, self.top.get(r, x)]

    def insert(self, x, y, rep):
        """The promise includes adj[x] after insertion equal to adj[rep]."""
        assert x != y and y not in self.adj[x] and y in self.adj[rep]
        attach = not self.adj[x]
        self.adj[x].add(y)
        self.adj[y].add(x)
        if attach:
            self.point[x] = self.point[y]
        else:
            assert self.root[self.point[x]] == self.root[self.point[y]]
            self.mark(self.point[x])
            self.mark(self.point[y])

    def query(self, x):
        if x in self.initially_empty:
            return len(self.adj[x]) >= 2
        v = self.point[x]
        top = self.top.get(self.root[v])
        return top is not None and self.under(top, v) and self.tree.contains(self.lo[v], self.hi[v])

class EligibleHull(Hull):
    """One peer with outlets. Inputs are events on the induced eligible graph.

    add(x,y,prior) takes the marked endpoint and an old eligible neighbour, or
    None for its first edge. enable(x,r,sample) takes a newly eligible point,
    its eligible representative and up to two distinct eligible neighbours.
    No expansion of an unbounded star is required.
    """
    def __init__(self, n, edges):
        super().__init__(n, edges)
        self.owner = {}
        for x in range(n):
            p = self.parent[x]
            if x not in self.live and p is not None:
                self.owner[x] = next(iter(self.adj[x] & self.live)) if p == n else p
        self.born = set(self.live)
        self.leaf, self.fired = {}, {}
        self.clock = 0

    def force(self, x):
        if x in self.born:
            return
        if x in self.leaf:
            self.born.add(x)
            x = self.leaf[x][0]
            if x in self.born or x in self.leaf:
                return
        self.mark(x)

    def add(self, x, y, prior):
        if prior is None:
            self.leaf[x] = y, self.clock
        else:
            self.force(x)
            self.force(y)
            self.force(prior)

    def enable(self, x, r, sample):
        if not sample:
            return
        if len(sample) == 1:
            self.add(x, sample[0], None)
            return
        self.born.add(x)
        self.force(r)
        self.clock += 1
        self.fired[r] = self.clock
        if r in self.owner:
            self.force(self.owner[r])

    def query(self, x):
        if x in self.born:
            return True
        if x in self.leaf:
            y, time = self.leaf[x]
            return self.fired.get(y, 0) > time
        if x in self.owner and self.owner[x] in self.fired:
            return True
        return super().query(x)
