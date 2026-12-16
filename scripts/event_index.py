"""Global old promotions on a fixed graph, under universal event support.

The input promises the named representative and the required peer count.
Records at one pair are exchangeable. On a positive step we rebuild.
"""
from event_product import edge, peel


def neighborhoods(n, pairs):
    rows = [set() for _ in range(n)]
    for a, b in pairs:
        rows[a].add(b)
        rows[b].add(a)
    return list(map(frozenset, rows))


def link_core(x, adj, weight, k):
    core = set(adj[x])
    while True:
        drop = {y for y in core if sum(weight[edge(x, z)] * weight[edge(z, y)]
                                       for z in core & adj[y]) < k}
        if not drop:
            return core
        core -= drop


class Triangles:
    """Produce neighbors of a pair only while peeling or preparing the index."""

    def __init__(self, adj):
        self.adj = adj

    def __getitem__(self, e):
        a, b = e
        for c in self.adj[a] & self.adj[b]:
            yield edge(a, c), edge(b, c)

    def items(self):
        for a, row in enumerate(self.adj):
            for b in row:
                if a < b:
                    yield (a, b), self[a, b]


class Index:
    def __init__(self, n, weights, k, q=2):
        assert q >= 2 and k >= 1
        self.n, self.k, self.q = n, k, q
        self.adj = neighborhoods(n, weights)
        self.link = Triangles(self.adj)
        self.matrix = [[0]*n for _ in range(n)]
        for (x, y), w in weights.items():
            self.matrix[x][y] = self.matrix[y][x] = w
        self.rebuild()

    @property
    def weights(self):
        """Snapshot for rebuilding and tests, never scanned on a negative step."""
        return {(x, y): self.matrix[x][y] for x in range(self.n)
                for y in self.adj[x] if x < y}

    def rebuild(self):
        n, m, k, q = self.n, self.weights, self.k, self.q
        adj = self.adj
        live = peel(m, self.link, k)
        if k <= q:
            self.stale = [bytearray(n) for _ in range(n)]
            self.short = [[None]*n for _ in range(n)]
            for (a, b), pairs in self.link.items():
                raw = list(pairs)
                self.stale[a][b] = (a, b) not in live or any(f not in live or g not in live
                                                             for f, g in raw)
                if len(raw) < k:
                    self.short[a][b] = [z for z in adj[a] & adj[b]]
        self.saved = neighborhoods(n, live)
        kinds = {}
        self.kind = [kinds.setdefault((a, s), len(kinds)) for a, s in zip(adj, self.saved)]
        self.source = list(range(n))
        if not q < k <= 2*q:
            return
        self.bad = [bool(link_core(x, adj, m, k) - self.saved[x]) for x in range(n)]
        if k != 2*q:
            return
        self.history = [bytearray(n) for _ in kinds]
        self.key = [[None]*n for _ in range(n)]
        for x in range(n):
            for h in adj[x]:
                candidates = (adj[x] & adj[h]) - self.saved[x]
                groups = {}
                for g in adj[x]:
                    ys = {y for y in candidates & adj[g] if m[edge(y, g)] >= q}
                    if len(ys) >= k-1:
                        groups[g] = ys
                union = set().union(*groups.values())
                if len(union) == k-1 and len(groups) == 1:
                    g, = groups
                    signatures = {self.kind[y] for y in union}
                    if len(signatures) == 1:
                        self.key[x][h] = signatures.pop(), g

    def update(self, x, h, peer=None):
        """Return (old promotion, certificate type). No scan to verify promises."""
        a, b = edge(x, h)
        k, q, m = self.k, self.q, self.matrix
        assert m[a][b]+1 >= q
        m[a][b] += 1
        m[b][a] += 1
        reason = 'quiet'
        if k <= q:
            few = self.short[a][b]
            if self.stale[a][b] and (few is None or sum(m[a][z]*m[b][z] for z in few) >= k):
                reason = 'local'
        elif self.kind[x] != self.kind[peer]:
            reason = 'signature'
        elif k <= 2*q:
            key = self.key[x][h] if k == 2*q else None
            if self.bad[self.source[peer]]:
                reason = 'link'
            elif key and self.history[key[0]][key[1]]:
                reason = 'key'
        if reason != 'quiet':
            self.rebuild()
            return True, reason
        if q < k <= 2*q:
            self.source[x] = self.source[peer]
            if k == 2*q:
                self.history[self.kind[x]][h] = 1
        return False, reason
