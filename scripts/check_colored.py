"""Recover colored faces and supports from uniform edges and any stated fixed bans."""
from collections import defaultdict
from itertools import combinations, count, product
from math import comb, prod

from bipartite_gates import incidence
from check_caps import labels


def subsets(a, k):
    return map(frozenset, combinations(a, k))


def profile(a, n):
    return tuple(sum(x == i for x, _ in a) for i in range(n))


def pick(a, r):
    groups = [combinations([v for v in a if v[0] == i], t) for i, t in enumerate(r)]
    for seq in product(*groups):
        yield frozenset(v for row in seq for v in row)


def cap(f, r, s):
    return prod(comb(a-b, c-b) for a, b, c in zip(f, r, s))


def physical(edges, r, s, bans, edit=None):
    # The oracle sees neither the list of blocks nor any port identities.
    adj = defaultdict(set)
    p = len(next(iter(edges)))
    for e in edges:
        for v in e:
            adj[v].update(e-{v})

    def legal(a):
        return not any(f <= a for f in bans) and all(b in edges for b in subsets(a, p))

    def extensions(a):
        return {z for z in set.intersection(*(adj[v] for v in a)) if legal(a | {z})}

    def maximal(a, pool):
        if not pool and not extensions(a):
            yield a
        while pool:
            z = pool.pop()
            u = a | {z}
            yield from maximal(u, {x for x in pool & adj[z] if legal(u | {x})})

    def search(a, pool, left):
        if not any(left):
            yield a
            return
        while pool and len(pool) >= sum(left):
            z = pool.pop()
            i = z[0]
            if left[i] and legal(a | {z}):
                residual = list(left)
                residual[i] -= 1
                yield from search(a | {z}, pool & adj[z], residual)

    if edit:
        born = list(maximal(edit, extensions(edit)))
        strong = True
        for f in born:
            for x in edit:
                extra = extensions(f-{x})-{x}
                assert extra, (f, x)
                strong &= any(v[0] == x[0] for v in extra)
        info = len(born), strong
    else:
        info = None
    # Distinct s-sets can induce identical r-neighborhoods.
    mot = [set(pick(w, r)) for w in search(frozenset(), set(adj), s)]
    return labels(set().union(*mot), mot), info


class Host:
    def __init__(self, e, r, s, j, k, n, compact=False):
        self.e, self.r, self.s, self.j = e, r, s, j
        self.p = sum(e)
        assert 2 <= self.p <= sum(s) and 0 < r[j] < s[j]
        self.ids = count()
        self.blocks, self.small, self.keys, self.bans = [], [], [], []
        self.m = list(s)
        while cap(self.m, r, s) < max(k, self.p+1):
            axis = j
            if compact:
                axis = min((i for i in range(len(r)) if r[i] < s[i]),
                           key=lambda i: (self.m[i]+1)/(self.m[i]+1-s[i]))
            self.m[axis] += 1
        self.top = cap(self.m, r, s)
        anchor = list(r)
        anchor[j] -= 1
        c = self.fill(set(), anchor)
        self.ports = [c | {self.point(j)} for _ in range(n)]

    def point(self, i):
        return i, next(self.ids)

    def fill(self, a, shape):
        have = profile(a, len(shape))
        assert all(x <= y for x, y in zip(have, shape))
        return frozenset(a).union(self.point(i) for i, y in enumerate(shape)
                                   for _ in range(y-have[i]))

    def pad(self, v, t):
        assert t >= 0
        for _ in range(t):
            self.small.append(self.fill(self.ports[v], self.s))

    def wires(self, edges):
        for x, y in edges:
            self.small.append(self.fill(self.ports[x] | self.ports[y], self.s))

    def backup(self, f, e, dest, other=None):
        for x in e:
            color = x[0] if other is None else other
            dest.append((f-{x}) | {self.point(color)})

    def switch(self, v):
        # Active edited color attains the minimum, or e does not fit r.
        y = self.ports[v]
        q = [min(a, b) for a, b in zip(self.e, self.r)]
        if tuple(q) == self.e:
            q[self.j] -= 1
        e = self.fill(next(pick(y, q)), self.e)
        self.keys.append(e)
        w = self.fill(y | e, self.s)
        self.small.append(w)
        self.backup(w, e, self.small)
        if len(e-y) == 1 and all(a <= b for a, b in zip(self.e, self.r)):
            for z in y-e:
                if z[0] == self.j:
                    f = self.fill(w-{z}, self.m)
                    self.blocks.append(f)
                    self.backup(f, e, self.blocks)
        return len(e-y)

    def shared(self, v, i, width):
        # Minimum slack is in an unedited type i.
        assert not self.e[i] and self.r[i] < self.s[i]
        y = self.ports[v]
        q = list(self.e)
        q[self.j] -= 1
        e = self.fill(next(pick(y, q)), self.e)
        self.keys.append(e)
        shape = list(self.s)
        shape[i] = width + 1
        u = self.fill(y | e, shape)
        special = sorted(z for z in u if z[0] == i)[:self.r[i]+2]
        if len(special) > self.p:
            # The p-shadow alone would complete this missing face.
            self.bans.append(frozenset(special))
        for z in special:
            f = u-{z}
            self.small.append(f)
            # Markers in backup blocks must not receive protection.
            self.backup(f, e, self.blocks)

    def split_switch(self, v, i, width):
        # Two incompatible sets of extra i-vertices, sharing the q
        # special points of the test port. A uniform edge can forbid
        # mixing only in the presence of up to p-2 special points.
        assert not self.e[i]
        y = self.ports[v]
        n = list(self.e)
        n[self.j] -= 1
        e = self.fill(next(pick(y, n)), self.e)
        self.keys.append(e)
        primary = self.fill(y | e, self.s[:i]+(self.r[i],)+self.s[i+1:])
        special = sorted(x for x in y if x[0] == i)
        common = special[:self.p-2]
        both = [primary | {self.point(i) for _ in range(width-self.r[i])}
                for _ in range(2)]
        for f in both:
            self.small.append(f)
            self.backup(f, e, self.blocks)
        for x in special:
            for base in ([both[0] | both[1]] if x in common else both):
                wing = base-{x}
                while cap(profile(wing, len(self.r)), self.r, self.s) < self.top:
                    wing = wing | {self.point(self.j)}
                self.blocks.append(wing)
                self.backup(wing, e, self.blocks)

    def weak(self, v, other, k):
        y = self.ports[v]
        q = list(self.e)
        q[self.j] -= 1
        e = self.fill(next(pick(y, q)), self.e)
        self.keys.append(e)
        shape = list(self.s)
        axis = other if self.s[other] > self.r[other] else self.j
        while cap(shape, self.r, self.s) < k:
            shape[axis] += 1
        f = self.fill(y | e, shape)
        self.small.append(f)
        self.backup(f, e, self.small, other)
        shape[self.j] -= 1
        return cap(shape, self.r, self.s)

    def run(self):
        ports = set(self.ports)
        background = set().union(*(set(pick(w, self.r)) for w in self.small))
        for a in background-ports:
            if not any(e <= a for e in self.keys):
                self.blocks.append(self.fill(a, self.m))
        edges = set().union(*(set(subsets(w, self.p)) for w in self.small+self.blocks))
        edges.difference_update(self.keys)
        yield physical(edges, self.r, self.s, self.bans)
        for edit in self.keys:
            edges.add(edit)
            yield physical(edges, self.r, self.s, self.bans, edit)


def switches():
    result = 0
    for e, r, s, j in [
            ((1, 1), (1, 1), (2, 2), 0), ((1, 1), (2, 2), (3, 3), 1),
            ((1, 1), (2, 1), (4, 1), 0), ((1, 2), (1, 2), (2, 3), 1),
            ((1, 1, 0), (1, 1, 1), (2, 1, 2), 0), ((1, 1), (1, 0), (2, 1), 0),
            ((1, 2), (1, 0), (2, 2), 0), ((1, 1), (2, 0), (3, 1), 0)]:
        b = max(1, sum(max(0, a-u) for a, u in zip(e, r)))
        target = 1 if any(x > y for x, y in zip(e, r)) else 2+r[j]-e[j]
        for omit in (0, 1):
            fixed = [(i, j) for i in range(3) for j in range(3, 6) if j-i != 3][omit:]
            fixed += [(i, i+6) for i in range(3)] + [(i+3, i+6) for i in range(3)]
            board = Host(e, r, s, j, b+4, 9)
            board.wires(fixed)
            for v in range(6):
                board.pad(v, b)
            for v in range(6, 9):
                assert board.switch(v) == b
            for t, (out, info) in enumerate(board.run()):
                if t:
                    assert info == (target, True), (e, r, s, info)
                core = labels(range(9), map(set, fixed+[(v,) for v in range(6, 6+t)]))
                assert all(out[y] == b+core[v] for v, y in enumerate(board.ports))
                assert all(out[y] == board.top for y in out.keys()-set(board.ports))
                assert (core[0] >= 3) == (not omit and t == 3)
            result += 1
    print('PASS.', result, 'typed streams, full port and background levels.')


def single_tests():
    # Duplicate a K3,3 or a K3,3 minus one edge. One extra contact
    # cannot support a source copy that lost two neighbors.
    for e, r, s, j, other, shared in [
            ((1, 1), (1, 1), (2, 2), 0, 1, False),
            ((1, 1), (1, 1), (2, 1), 0, 1, False),
            ((1, 1), (2, 1), (4, 1), 0, 1, False),
            ((2, 0), (2, 0), (3, 1), 0, 1, True),
            ((2, 0), (4, 1), (5, 2), 0, 1, True),
            ((3, 0), (4, 1), (5, 2), 0, 1, True),
            ((2, 0), (3, 0), (4, 2), 0, 1, True)]:
        for missing in (True, False):
            t = s[other]-r[other]
            width = s[other]
            while shared and comb(width-r[other], t) < 5:
                width += 1
            k = 1+comb(width-r[other], t) if shared else 6
            host = Host(e, r, s, j, k, 13, compact=True)
            a = [(u, v) for u, v in product(range(6), range(6, 12))
                 if not (missing and u < 2 and v < 8)]
            host.wires(a+[(0, 12)])
            for v in range(12):
                host.pad(v, k-6)
            if shared:
                host.shared(12, other, width)
                expected = r[other]+2, True
                h = 0
            else:
                h = host.weak(12, other, k)
                expected = 1, False
            host.pad(12, k-1-h)
            (before, _), (after, info) = list(host.run())
            assert info == expected, (e, r, s, info)
            ports = host.ports
            assert all((before[y] >= k) != missing for y in ports)
            assert after[ports[12]] >= k
            assert {y for y in before if before[y] < k <= after[y]} == (
                {ports[12]} if missing else set())
    print('PASS. Shared-facet and cross-type replacement tests on both truth values.')


def split_tests():
    for p, d, degree in [(2, 0, 2), (2, 1, 1), (2, 2, 1), (3, 1, 1), (3, 2, 1)]:
        e, r = (p, 0), (2*d+2 if p == 2 else p+d, d)
        s = (r[0]+1, d+degree)
        k = degree+2
        for missing in (False, True):
            # Source is a K3,3 with or without an edge.
            graph = list(product(range(3), range(3, 6)))[int(missing):]
            host = Host(e, r, s, 0, k, 6, compact=True)
            host.wires(graph)
            for v in range(6):
                host.pad(v, k-3)
            host.split_switch(0, 1, d+degree+1)
            assert not host.bans
            (pre, _), (post, info) = list(host.run())
            assert info == (2*d+2-min(p-2, d), True), (r, s, info)
            assert (pre[host.ports[0]] >= k) != missing
            assert post[host.ports[0]] >= k, (p,d,degree,k,post[host.ports[0]])
            assert any(pre[v] < k <= post[v] for v in pre) == missing
    print('PASS. Split construction on graphs and uniform hypergraphs, no extra bans.')


def feedback():
    # The old bipartite gate at (3,3) supplies the low-threshold test.
    for bit in (True, False):
        cells, keys, marks, _ = incidence([[[1]] if bit else [[]], [[0]]], [1], 3, 3)
        x, y = keys[0]
        n = 1+max(max(edge) for edge in cells)
        fixed = list(cells-{keys[0]})
        for e, r, s in [((2,), (2,), (3,)), ((1, 1), (1, 1), (2, 2)),
                        ((1, 1), (1, 0), (2, 1))]:
            host = Host(e, r, s, 0, 4, n)
            host.wires(fixed)
            for v in range(n):
                if v != y:
                    host.pad(v, 1)
            assert host.switch(y) == 1
            (pre, _), (post, info) = list(host.run())
            expected = 2+r[0]-e[0] if all(a <= b for a, b in zip(e, r)) else 1
            assert info == (expected, True)
            assert pre[host.ports[marks[0]]] < 4
            assert (post[host.ports[marks[0]]] >= 4) == bit
            assert any(pre[t] < 4 <= post[t] for t in pre) == bit
    print('PASS. Core feedback and unary activation at target level four.')


if __name__ == '__main__':
    switches()
    single_tests()
    feedback()
    split_tests()
