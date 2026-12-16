"""One common star realizes three independent positive existential verifiers.

A formula is (variable_count, clauses), with the m enable variables first.
Each clause is a list of at most three signed 1-based variable indices.
"""
from itertools import combinations, product

from check_parts import edge

A, B, D, G, E, R = range(6)
H, K = 2, 5


def rainbow(colors, p, f):
    """A three-label transversal block sharing exactly the edge f."""
    slots = []
    for j in range(p):
        for l in range(3):
            for i in range(H):
                if not i and l < 2 and colors[f[l]] == j:
                    v = f[l]
                else:
                    v = len(colors)
                    colors.append(j)
                slots.append((v, j, l))
    return {edge(u, v) for (u, j, l), (v, k, b) in combinations(slots, 2)
            if j != k and l != b}


class Profiles:
    def __init__(self, m, c, t, q):
        self.colors = []
        self.edges = set()
        self.logic = set()
        self.m = m
        self.inputs = list(range(6, 6+m))
        n = max(c[0], t[0])
        for variables, clauses in (c, t, q):
            assert variables >= m >= 1 and all(len(row) <= 3 for row in clauses)
            assert all(0 < abs(v) <= variables for row in clauses for v in row)
        self.data = [(6+m+2*i, 7+m+2*i) for i in range(n)]
        self.check = list(range(6+m+2*n, 6+m+3*n))
        self.clause = list(range(6+m+3*n, 6+m+3*n+max(len(c[1]), len(t[1]))))
        self.p = max(6+m+3*n+len(self.clause), 1+q[0]+len(q[1]))
        self.x, self.h = self.point(A), self.point(B)
        self.y = [self.point(j) for j in self.inputs]
        self.keys = [edge(self.x, v) for v in self.y]
        self.probe = edge(self.x, self.h)
        self.selector(*q)
        self.pool = {}
        self.support(*t)
        self.raw = self.edges.copy()
        self.permanent = self.raw-self.logic
        self.boundary = len(self.colors)
        self.helpers = set()
        self.degree(*c)
        self.base = self.edges.copy()
        assert self.base.isdisjoint(self.keys)
        assert all(self.colors[u] != self.colors[v] for u, v in self.base)

    def point(self, j):
        self.colors.append(j)
        return len(self.colors)-1

    def connect(self, a, b):
        self.edges.add(edge(a, b))

    def selector(self, n, clauses):
        """Unique extension by the first true position in each clause."""
        parts = self.inputs+[j for j in range(self.p) if j not in [A, *self.inputs]]
        groups = [[(self.x, {})]]
        for i in range(n):
            yes = self.y[i] if i < self.m else self.point(parts[i])
            groups.append([(yes, {i: True}), (self.point(parts[i]), {i: False})])
        for j, row in enumerate(clauses):
            items = []
            for i in range(len(row)):
                word = {}
                for k, literal in enumerate(row[:i+1]):
                    v = abs(literal)-1
                    sign = (literal > 0) == (k == i)
                    if v in word and word[v] != sign:
                        break
                    word[v] = sign
                else:
                    items.append((self.point(parts[n+j]), word))
            groups.append(items)
        for j in parts[n+len(clauses):]:
            groups.append([(self.point(j), {})])
        for left, right in combinations(groups, 2):
            for (u, a), (v, b) in product(left, right):
                if edge(u, v) not in self.keys and all(b.get(j, s) == s for j, s in a.items()):
                    self.connect(u, v)

    def plan(self, n, clauses, tri):
        """Each alternative is a new neighbor with the listed quota caps."""
        ends = (A, B) if tri else (A, D)
        cap = {j: 1 for j in range(self.p) if j not in ends}
        cap[R] = 2
        groups = {j: [{}] for j in cap if j != G}
        for i, (u, v) in enumerate(self.data[:n]):
            cap[u] = cap[v] = 2
            groups[u] = [{}, {}]
            groups[v] = [{}, {}]
            groups[self.check[i]] = [{u: 1}, {v: 1}]
        for j, row in enumerate(clauses):
            groups[self.clause[j]] = [
                {self.data[abs(x)-1][int(x > 0)]: 1} for x in row]
        slack = [{u: 1, v: 1} for u, v in self.data[:n]]
        groups[R] = [{}]+slack
        for i, j in enumerate(self.inputs):
            groups[j] = [{self.data[i][0]: 1}]+slack
        return cap, groups

    def spoke(self, root, v, caps):
        """Give a logical edge fixed witnesses in each requested part."""
        self.connect(root, v)
        self.logic.add(edge(root, v))
        for j in range(self.p):
            if j in (self.colors[root], self.colors[v]):
                continue
            for b in range(caps.get(j, H)):
                key = root, j, b
                if key not in self.pool:
                    self.pool[key] = self.point(j)
                    self.connect(root, self.pool[key])
                self.connect(v, self.pool[key])

    def support(self, n, clauses):
        self.logic.add(self.probe)
        self.connect(self.x, self.h)
        for y in self.y:
            self.connect(self.h, y)
        caps, groups = self.plan(n, clauses, True)
        for j, alternatives in groups.items():
            for limits in alternatives:
                v = self.point(j)
                self.connect(self.x, v)
                self.spoke(self.h, v, limits)
        guard = self.point(G)
        for a, other in [(self.h, A), (self.x, B)]:
            test = self.point(E)
            self.connect(guard, test)
            self.spoke(a, test, {other: 1})
            self.spoke(a, guard, {**caps, E: 0})

    def box(self, owner=None, low=False):
        left, right = [], []
        for j in range(self.p):
            n = K-int(low and j == D)
            if owner is not None and j == self.colors[owner]:
                left.append(owner)
                n -= 1
            left.extend(self.point(j) for _ in range(n))
            right.append([self.point(j) for _ in range(K-int(low and j == D))])
        for u in left:
            for j, row in enumerate(right):
                if j != self.colors[u]:
                    for v in row:
                        self.connect(u, v)
        return right

    def feed(self, v, pool, caps):
        for j, row in enumerate(pool):
            if j != self.colors[v]:
                for w in row[:caps.get(j, K)]:
                    self.connect(v, w)

    def degree(self, n, clauses):
        self.box(self.x, True)
        self.low = set(range(self.boundary, len(self.colors)))
        for v in self.y:
            self.box(v)
        for v in self.box()[D]:
            self.connect(self.x, v)
        caps, groups = self.plan(n, clauses, False)
        for j, alternatives in groups.items():
            for limits in alternatives:
                v = self.point(j)
                self.connect(self.x, v)
                self.feed(v, self.box(), limits)
                self.helpers.add(v)
        guard, test = self.point(G), self.point(E)
        self.helpers.update([guard, test])
        self.connect(self.x, guard)
        self.connect(guard, test)
        self.feed(guard, self.box(), {**caps, E: 0})
        self.feed(test, self.box(), {A: 1})

    def snapshot(self, mask):
        return self.base | {e for i, e in enumerate(self.keys) if mask >> i & 1}

    def expanded(self):
        """Return colors and extra fixed edges for full truss protection."""
        colors = self.colors.copy()
        fixed = self.permanent.copy()
        for x, y in self.keys:
            for j in range(self.p):
                if j in (A, self.colors[y]):
                    continue
                for _ in range(H):
                    z = len(colors)
                    colors.append(j)
                    fixed.update([edge(x, z), edge(y, z)])
        extra = fixed-self.permanent
        for f in sorted(fixed):
            extra.update(rainbow(colors, self.p, f))
        return colors, extra-self.base
