"""Rebuild physical switches. Recover supports solely from pairs and attributes."""
from collections import defaultdict, deque
from itertools import combinations, product

from check_caps import labels, triangle_motifs
from check_hub_truss import Host
from check_sign_edit import truss
from check_time_events import pair


class Graph:
    def __init__(self, k, temporal, formula, extra=0):
        # Root asks for the master and possibly one additional clause.
        # Literal j,i has index 1+2*j+i. A spare bit tests true-to-true.
        self.t, self.k = temporal, k
        n = 1 + int(any(x >= 3 for x in formula))
        gates = [[[2]] + ([formula] if formula else [])] + [[[0]] for _ in range(2*n)]
        ports = range(1, 2*n+1)
        self.h = h = Host(gates, ports)
        self.base = {e: (4 if e[0] < 3 and e[1] in h.rows else 3) if temporal else 0
                     for e in h.edges}
        self.data, self.fixed, self.pivots = dict(self.base), {}, []
        for e in self.base:
            for _ in range(k-2):
                self.pad(e, k, (3, 4))
            if temporal:
                for _ in range(k+1):
                    self.pad(e, k+1, (1, 5))
        for j in range(n):
            y = h.new()
            z = (0, y)
            self.pivots.append(z)
            self.data[z] = 0
            for i in (0, 1):
                if not temporal:
                    fillers = k+extra-1 if i or not extra else k+extra
                    self.fan(y, i, fillers)
                if extra and not i:
                    continue
                c = h.ports[1+2*j+i]
                self.pad((1, c), k, (3, 4))
                self.pin(pair(c, y), k, 2+2*i if temporal else i)
            if temporal:
                for _ in range(k-1):
                    self.pad(z, k, (3, 3))

    def pin(self, e, k, attr):
        x, y = e
        blocks = [[x], [y], []]
        for b in blocks:
            b.extend(self.h.new() for _ in range(k-len(b)))
        for left, right in combinations(blocks, 2):
            for a, b in product(left, right):
                f = pair(a, b)
                self.data[f] = attr if self.t or y in f else 0
                self.fixed[f] = k

    def pad(self, e, k, times):
        a = self.h.new()
        for x, t in zip(e, times):
            self.pin((x, a), k, t if self.t else 0)

    def fan(self, y, sign, size):
        # size fillers. Protect each endpoint face at exactly this level
        # (at least k). Only edges of the filler clique are shared.
        d = max(self.k, size)
        common = [self.h.new() for _ in range(size)]
        for x in (0, y):
            block = [x]+common+[self.h.new() for _ in range(d+1-size)]
            for e in combinations(block, 2):
                self.data[e] = sign if y in e else 0
                self.fixed[e] = d

    def snapshot(self, bits, radius=3):
        g = self.data.copy()
        for e, b in zip(self.pivots, bits):
            if b is None:
                del g[e]
            else:
                g[e] = 6*b if self.t else b
        if self.t:
            def active(t):
                times = list(map(g.get, t))
                return max(times)-min(times) <= radius
            flags = {frozenset(t) for t in triangle_motifs(g) if active(t)}
            levels = labels(g, flags)
        else:
            levels, flags = truss(g)
        assert all(levels[e] == d for e, d in self.fixed.items())
        assert levels.keys() == self.base.keys() | self.fixed.keys() | (set(self.pivots) & g.keys())
        return g, levels, flags


def affected(g, z):
    # Any changed maximal balanced clique is a subset of this local set.
    # Test maximality against the whole graph, including private blocks.
    adj = defaultdict(set)
    for a, b in g:
        adj[a].add(b)
        adj[b].add(a)
    x, y = z
    local = sorted({x, y} | (adj[x] & adj[y]))

    def ok(s):
        return all(pair(i, j) in g for i, j in combinations(s, 2)) and all(
            g[pair(i, j)] ^ g[pair(j, l)] == g[pair(i, l)] for i, j, l in combinations(s, 3))

    return {s for r in range(1, len(local)+1) for s in combinations(local, r)
            if ok(s) and not any(ok(s+(v,)) for v in set.intersection(*(adj[u] for u in s)))}


def signed(k, extra):
    for formula in ([], [3, 4]):
        # For the second example both literals are alternatives, always true.
        if extra and formula:
            continue
        a = Graph(k, False, formula, extra)
        for on in ([0, 1] if formula else [0]):
            old, new = [a.snapshot([b, on]) for b in (0, 1)]
            z = a.pivots[0]
            for g, d, t in (old, new):
                assert sum(z in f for f in t) == k+extra
            p, q = (affected(g, z) for g, _, _ in (old, new))
            assert (len(p-q), len(q-p)) == (2-int(bool(extra)), 2)
            assert all(old[1][e] == k-1 for e in a.base)
            assert new[1][a.h.probe[0]] == k
            assert old[1][z] == (k+extra if extra else k-1)
            assert new[1][z] == (k+extra-1 if extra else k)
            for e in a.base:
                assert new[1][e] in (k-1, k)
    # Contradictory output: neither polarity can sustain feedback.
    a = Graph(k, False, [1], extra)
    old, new = (a.snapshot([b])[1] for b in (0, 1))
    assert all((old[e] >= k) == (new[e] >= k) for e in old)
    assert {e for e in old if old[e] != new[e]} == (set(a.pivots) if extra else set())


def hidden(k):
    # A separate read-only probe on a stationary root spoke.
    a = Graph(k, False, [])
    u, w = a.h.probe[0]
    assert u == 0
    y = a.h.new()
    z = (u, y)
    a.pivots.append(z)
    a.fan(y, 0, k)
    a.fan(y, 1, k-1)
    a.pin(pair(w, y), k, 1)
    for truth in (0, 1):
        old, new = (a.snapshot([truth, b]) for b in (0, 1))
        p, q = (affected(g, z) for g, _, _ in (old, new))
        assert (len(p-q), len(q-p)) == (1, 2)
        assert all(sum(z in f for f in t) == k for _, _, t in (old, new))
        assert (old[1][u, w] == k) == bool(truth)
        assert (old[1] == new[1]) == bool(truth)


def temporal(k, formula):
    a = Graph(k, True, formula)
    h = a.h
    states = list(product((0, 1), repeat=len(a.pivots)))
    for radius in range(6):
        prev = {}
        for bits in states:
            g, d, t = a.snapshot(bits, radius)
            yes = bool(bits[0] and (not formula or 3+bits[1] in formula))
            for e in a.base:
                if radius != 3 or not yes:
                    assert d[e] == (0 if not radius else k-1 if radius <= 3 else k+1)
                else:
                    assert k-1 <= d[e] <= k
            for j, z in enumerate(a.pivots):
                assert sum(z in f for f in t) == (0 if radius < 3 else k + int(radius > 3))
                assert d[z] == (0 if radius < 3 else k if radius > 3 or yes else k-1)
                if radius == 3:
                    for i in (0, 1):
                        assert (d[h.probe[1+2*j+i]] == k) == (yes and bits[j] == i)
            if radius == 3:
                assert (d[h.probe[0]] == k) == yes
            for other, (u, v, ok) in prev.items():
                if sum(x != y for x, y in zip(bits, other)) == 1:
                    assert len(v-t) == len(t-v) == int(radius == 3)
                    assert any(d[e] != u[e] for e in a.base) == (radius == 3 and (yes or ok))
            prev[bits] = d, t, yes
        if formula == [4]:
            # Simulate an expired variable with no replacement on its pair.
            _, absent, _ = a.snapshot([1, None], radius)
            assert all(absent[e] == prev[0, 0][0][e] for e in absent)


def fifo():
    # FIFO order is independent of the bit. A zero relocates the arrival
    # to a disconnected pair. The master is always the second expiration.
    a = Graph(2, True, [4])
    master, bit = a.pivots
    dummy = (a.h.new(), a.h.new())
    for times in ((3, 3), (3, 2), (3, 4)):
        a.pad(dummy, a.k, times)
    order = [bit, master] + sorted(a.data.keys()-{bit, master}, key=a.data.get)
    assert all(1 <= a.data[e] <= 5 for e in order[2:])
    for value in (0, 1):
        queue = deque((e, a.data[e]) for e in order)
        before = dict(queue)
        for outgoing, incoming in ((bit, bit if value else dummy), (master, master)):
            assert queue.popleft() == (outgoing, 0)
            queue.append((incoming, 6))
            after = dict(queue)
            assert len(after) == len(queue) == len(order)
            survivors = before.keys()-{outgoing}
            assert survivors == after.keys()-{incoming}
            assert all(before[e] == after[e] for e in survivors)
            for radius in (0, 1, 2, 3, 4, 5, 6):
                def solve(g, pivot):
                    def active(t):
                        ts = list(map(g.get, t))
                        return max(ts)-min(ts) <= radius
                    t = [f for f in triangle_motifs(g) if active(f)]
                    return labels(g, t), sum(pivot in f for f in t)
                l, lost = solve(before, outgoing)
                r, born = solve(after, incoming)
                assert lost == born == (0 if radius < 3 else 2 + int(radius > 3))
                yes = bool(value and outgoing == master and radius == 3)
                assert any(l[e] != r[e] for e in survivors) == yes
                assert (r[a.h.probe[0]] >= 2) == (yes or radius > 3)
            before = after


def exhaustive(n):
    z = (0, 1)
    cnt = hits = 0
    edges = list(combinations(range(n), 2))
    # Fix signs at 0 by switching. With six vertices test all four common
    # neighbors, the first size that permits two unsaturated sides.
    def choices(a):
        if n == 6 and a < 2:
            return [0] if a == 0 else [0, 1]
        return [None, 0] if a == 0 else [None, 0, 1]
    for bits in product(*(choices(a) for a, _ in edges[1:])):
        g = {e: b for e, b in zip(edges, (0, *bits)) if b is not None}
        h = dict(g)
        h[z] = 1
        a, t = truss(g)
        b, u = truss(h)
        r = sum(z in f for f in t)
        if r != sum(z in f for f in u):
            continue
        cnt += 1
        if a[z] == r or b[z] == r:
            s = {e for e in a if a[e] >= r}
            assert (a == b) == (z in s and all(
                sum(e in f and f <= s for f in u) >= r for e in s))
            hits += 1
        else:
            assert len(affected(g, z) ^ affected(h, z)) >= 4
    return cnt, hits


if __name__ == '__main__':
    for k in (2, 3):
        hidden(k)
        for extra in (0, 1, 2):
            signed(k, extra)
    temporal(2, [4])
    temporal(2, [3, 4])
    temporal(3, [])
    fifo()
    counts = [exhaustive(n) for n in (5, 6)]
    assert counts[1][0] > counts[1][1]
    print('PASS. Equal-count flips, saturated cases:', counts)
