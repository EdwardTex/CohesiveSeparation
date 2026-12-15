"""Support two with two independent covering vertices at 0 and 1.

Fast time is charged only on histories with every old label frozen. The
algorithm must still be exact if old edges enter their first triangle.
"""
from itertools import combinations, product
from random import Random

from check_caps import labels, triangle_motifs
from check_hub_boundary import level
from check_one_birth import edge, neighbors


class Seeded:
    def __init__(self, n, edges):
        self.edges = set(edges)
        self.mark = set().union(*(set().union(*t) for t in triangle_motifs(edges)))-{0, 1}
        self.adj = neighbors(range(n), edges)
        self.known = [list(pool & self.mark) for pool in self.adj]
        self.slow = None
        self.mate = list(range(n))
        self.root = list(range(n))
        self.weight = [1]*n
        self.closed = [False]*n
        for x, y in edges:
            if x in self.mark and y in self.mark and self.common(x) and self.common(y):
                self.link(x, y)

    def common(self, x):
        return x in self.adj[0] and x in self.adj[1]

    def find(self, x):
        while self.root[x] != x:
            x = self.root[x]
        return x

    def link(self, x, y):
        # In the flag-only version the first three lines suffice.
        u, v = self.mate[x], self.mate[y]
        cycle = u == y
        self.mate[u], self.mate[v] = v, u
        i, j = self.find(x), self.find(y)
        assert (i == j) == cycle
        if cycle:
            self.closed[i] = True
        else:
            if self.weight[i] < self.weight[j]:
                i, j = j, i
            self.root[j] = i
            self.weight[i] += self.weight[j]
        return cycle

    def live(self, e):
        if self.slow is not None:
            return e in self.slow
        return all(x < 2 or self.closed[self.find(x)] for x in e)

    def insert(self, e):
        x, y = e
        assert x < y and y >= 2 and e not in self.edges
        self.edges.add(e)
        self.adj[x].add(y)
        self.adj[y].add(x)
        if x >= 2:
            if x in self.mark:
                self.known[y].append(x)
            if y in self.mark:
                self.known[x].append(y)
        if self.slow is not None or any(
                v >= 2 and v not in self.mark and self.common(v) and self.known[v]
                for v in e):
            # Only on a history which is already outside the timing guarantee.
            old = self.slow if self.slow is not None else {f for f in self.edges-{e} if self.live(f)}
            self.slow = level(self.edges)[1]
            return bool(self.slow-old-{e})
        if x >= 2:
            return (x in self.mark and y in self.mark and self.common(x) and
                    self.common(y) and self.link(x, y))
        if y not in self.mark or not self.common(y):
            return False
        assert len(self.known[y]) <= 4
        result = False
        for v in self.known[y]:
            if self.common(v):
                result |= self.link(y, v)
        return result


def trial(n, start, edits):
    host = Seeded(n, start)
    edges = set(start)
    ts = list(triangle_motifs(edges))
    prev = labels(edges, ts)
    frozen = True
    for key in edits:
        edges.add(key)
        new = list(triangle_motifs(edges))
        fresh = [t for t in new if key in t]
        assert all(0 in set().union(*t) or 1 in set().union(*t) for t in new)
        assert all(sum(e in t for t in new) <= 2 for e in set().union(*fresh))
        lost = {e for t in fresh for e in t if e != key and not prev[e]}
        assert len(lost) <= 1
        table = labels(edges, new)
        frozen &= all(prev[e] == table[e] for e in prev)
        want = any(prev[e] < 2 == table[e] for e in prev)
        assert host.insert(key) == want
        assert all(host.live(e) == (table[e] == 2) for e in edges)
        assert not frozen or host.slow is None
        prev = table
    return host.slow is not None


def random_streams():
    rng = Random(612)
    switches = checks = 0
    for _ in range(1200):
        n = 10
        possible = list(product(range(2), range(2, n)))+list(product(range(2, 6), range(6, n)))
        rng.shuffle(possible)
        edges, start, edits = set(), set(), []
        cut = rng.randrange(len(possible))
        for i, e in enumerate(possible):
            ts = list(triangle_motifs(edges | {e}))
            touches = {u for t in ts for u in t}
            if any(sum(u in t for t in ts) > 2 for u in touches):
                continue
            old = {u for t in ts if e not in t for u in t}
            if i >= cut:
                if len(touches-old-{e}) > 1:
                    continue
                edits.append(e)
            else:
                start.add(e)
            edges.add(e)
        # Leaves keep singleton maxima out of the loss count.
        start.update((x, n+x) for x in range(n))
        switches += trial(2*n, start, edits)
        checks += len(edits)
    assert 0 < switches < 1200
    print('PASS.', checks, 'updates across 1200 legal streams,', switches, 'fallbacks.')


def one_birth(mat, u, v):
    n = len(mat)
    size = 2+4*n
    rows = range(2, 2+n)
    cols = range(2+n, 2+2*n)
    edges = {(i, i+size) for i in range(size)}
    for j, y in enumerate(cols):
        p, q = y+n, y+2*n
        edges.update([(1, y), (1, p), (y, p), (0, p), (0, q), (p, q)])
        edges.update((x, y) for i, x in enumerate(rows) if mat[i][j])
    edits = [(0, y) for y, bit in zip(cols, v) if bit]+[(0, x) for x, bit in zip(rows, u) if bit]
    ts = list(triangle_motifs(edges))
    before = labels(edges, ts)
    promoted = False
    for e in edits:
        edges.add(e)
        ts = list(triangle_motifs(edges))
        added = [t for t in ts if e in t]
        if len(added) > 1 or any(sum(f in t for t in ts) > 2 for f in set().union(*added)):
            return None
        now = labels(edges, ts)
        assert max(now.values()) == 1
        gain = [f for f in before if now[f] != before[f]]
        assert len(gain) <= 1
        promoted |= bool(gain)
        before = now
    return promoted


if __name__ == '__main__':
    random_streams()
    bits = list(product(range(2), repeat=2))
    count = 0
    for a, b, u, v in product(bits, repeat=4):
        hits = sum(u[i]*v[j]*row[j] for i, row in enumerate([a, b]) for j in range(2))
        result = one_birth([a, b], u, v)
        if hits <= 1:
            assert result == bool(hits)
        if result is not None:
            assert result == bool(hits)
            count += 1
    print('PASS.', count, 'legal one-birth histories including every zero and isolated hit.')
