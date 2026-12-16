"""Compile a monotone feedback system to a core on a physical graph.
Channel 0 is incoming / positive. In multipartite graphs the high
quota is coordinate 1. All constants are fixed for a chosen model.
"""
from itertools import combinations, permutations, product


class Host:
    def __init__(self, mode, quotas, rules, switches):
        """rules[v] is (threshold, list of predecessor gates).
        A switch is unary and initially missing its final incidence.
        With unit quotas in >=4 parts a two-input AND uses two colours.
        """
        self.mode = mode
        self.q = tuple(quotas)
        self.B = B = max(self.q)
        parts = mode == 'parts'
        assert min(self.q) > 0 and self.q[1 if parts else 0] == B
        assert len(self.q) >= 3 if parts else len(self.q) == 2
        self.part = {}
        self.anchor, self.records = set(), set()
        self.gates = [self.fresh(0) for _ in rules]
        self.switch = {}
        for v, (k, src) in enumerate(rules):
            target = self.gates[v]
            split = parts and B == 1 and k == 2
            if split:
                assert len(self.q) >= 4 and len(src) == 2
            if v in switches:
                assert k == len(src) == 1
                k = B
            self.fill([target], {int(parts): 1 if split else k})
            for args in ([src] if split else [[w] for w in src]):
                copies = B if v in switches else 1
                last = [self.fresh(1) for _ in range(copies)]
                if parts:
                    if B == 1 and len(self.q) >= 4 and len(args) == 1:
                        args = args * 2
                    for c, w in enumerate(args, 2):
                        mid = self.fresh(c)
                        self.join(self.gates[w], mid)
                        self.fill([mid], {0: 1})
                        for y in last:
                            self.join(mid, y)
                    self.fill(last, {c: 1 for c in range(2, 2+len(args))})
                else:
                    for y in last:
                        self.join(self.gates[args[0]], y, int(mode == 'signed'))
                    self.fill(last, {int(mode == 'signed'): 1})
                for y in last:
                    rec = self.join(y, target)
                if v in switches:
                    self.switch[v] = rec, last
                    self.records.remove(rec)

    def fresh(self, c=0, permanent=False):
        i = len(self.part)
        self.part[i] = c
        if permanent:
            self.anchor.add(i)
        return i

    def join(self, x, y, tag=0):
        assert x != y
        if self.mode == 'parts':
            assert self.part[x] != self.part[y]
        if self.mode != 'directed':
            x, y = sorted((x, y))
        e = x, y, tag
        self.records.add(e)
        return e

    def block(self, c):
        B = self.B
        if self.mode == 'directed':
            A = [self.fresh(permanent=True) for _ in range(B+1)]
            for x, y in permutations(A, 2):
                self.join(x, y)
            return A[0]
        if self.mode == 'signed':
            A, C = [[self.fresh(permanent=True) for _ in range(B+1)] for _ in range(2)]
            for group in (A, C):
                for x, y in combinations(group, 2):
                    self.join(x, y)
            for i, x in enumerate(A):
                for j, y in enumerate(C):
                    if i != j:
                        self.join(x, y, 1)
            return A[0]
        parts = [[self.fresh(i, True) for _ in range(B)] for i in range(len(self.q))]
        for left, right in combinations(parts, 2):
            for x, y in product(left, right):
                self.join(x, y)
        return parts[c][0]

    def fill(self, group, active):
        for c, k in enumerate(self.q):
            if self.mode == 'parts' and self.part[group[0]] == c:
                continue
            amount = k-active[c] if c in active else self.B
            assert amount >= 0
            for _ in range(amount):
                y = self.block(c)
                for x in group:
                    if self.mode == 'directed' and c == 0:
                        self.join(y, x)
                    else:
                        self.join(x, y, c if self.mode == 'signed' else 0)

    def graph(self, enabled):
        return self.records | {self.switch[v][0] for v in enabled}

    def adj(self, enabled):
        out = {x: [set() for _ in self.q] for x in self.part}
        for x, y, c in self.graph(enabled):
            if self.mode == 'directed':
                out[x][1].add(y)
                out[y][0].add(x)
            elif self.mode == 'signed':
                out[x][c].add(y)
                out[y][c].add(x)
            else:
                out[x][self.part[y]].add(y)
                out[y][self.part[x]].add(x)
        return out

    def peel(self, N, q, domain=None, rounds=None):
        S = set(self.part if domain is None else domain)
        while rounds is None or rounds > 0:
            T = {x for x in S if all(
                (self.mode == 'parts' and self.part[x] == c) or len(N[x][c] & S) >= k
                for c, k in enumerate(q) if k)}
            if T == S:
                return S
            S = T
            if rounds is not None:
                rounds -= 1
        return S

    def old_bits(self, N, q):
        """Direct labels on a silent single-switch circuit with bounded fanout."""
        if max(q) > self.B:
            if self.mode != 'parts' or sum(i > 0 for i in q) >= 3:
                return set()
            colors = {c for c, k in enumerate(q) if k}
            # At most two positive parts. Solve only their small components.
            left = {x for x in N if self.part[x] in colors}
            active = set()
            while left:
                stack = [left.pop()]
                S = set(stack)
                while stack:
                    v = stack.pop()
                    for c in colors:
                        more = N[v][c] & left
                        S.update(more)
                        stack.extend(more)
                        left -= more
                active |= self.peel(N, q, S)
            return active | {x for x in N if self.part[x] not in colors and
                             all(len(N[x][c] & active) >= q[c] for c in colors)}
        if self.mode == 'directed':
            return set(N) if q[0] < self.B else self.anchor
        if self.mode == 'signed':
            if q[1] != self.q[1]:
                return self.peel(N, q, rounds=3)
            return set(N) if q[0] < self.B else self.anchor
        if len(q) >= 4 and self.B == 1:
            if q[0] and q[1] and (q[2] or q[3]):
                return self.anchor
            return self.peel(N, q, rounds=4)
        if q[0] != self.q[0] or q[2] != self.q[2]:
            return self.peel(N, q, rounds=4)
        return set(N) if q[1] < self.B else self.anchor
