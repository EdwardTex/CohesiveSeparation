"""Universal event support. Physical pairs have positive integer multiplicities."""
from collections import defaultdict, deque
from itertools import combinations, product

from check_hub_truss import Host
from check_one_birth import edge


def links(weights):
    higher, out = defaultdict(set), {e: [] for e in weights}
    for a, b in weights:
        higher[a].add(b)
    for a, b in weights:
        for c in higher[a] & higher[b]:
            tri = [(a, b), (a, c), (b, c)]
            for i, e in enumerate(tri):
                out[e].append((tri[i-1], tri[i-2]))
    return out


def peel(weights, link, k):
    count = {e: sum(weights[f]*weights[g] for f, g in pairs)
             for e, pairs in link.items()}
    todo = deque(e for e in count if count[e] < k)
    while todo:
        e = todo.popleft()
        del count[e]
        for f, g in link[e]:
            if f in count and g in count:
                for a, b in ((f, g), (g, f)):
                    old = count[a]
                    count[a] -= weights[e]*weights[b]
                    if old >= k > count[a]:
                        todo.append(a)
    return set(count)


def flags(link, live):
    return {e: e not in live or any(f not in live or g not in live for f, g in pairs)
            for e, pairs in link.items()}


def old_rise(e, weights, link, stale):
    # Before doubling e, on a quota-two prefix with unchanged pair bits.
    pairs = link[e]
    if len(pairs) != 1:
        return len(pairs) >= 2 and stale[e]
    f, g = pairs[0]
    return stale[e] and weights[f]*weights[g] >= 2


class Product:
    def __init__(self, k, q=2):
        assert 2 <= q <= k
        self.q = q
        self.k, self.next_id = k, 0
        self.weights, self.edits, self.centers = {}, {}, {}
        self.probe = None
        self.baseline = set()

    def new(self):
        self.next_id += 1
        return self.next_id

    def add(self, a, b, w=1):
        e = edge(a, b)
        assert e not in self.weights
        self.weights[e] = w

    def block(self, group, a):
        # Independent group joined to a clique of size k+1 containing a.
        clique = [a] + [self.new() for _ in range(self.k)]
        for x, y in combinations(clique, 2):
            self.add(x, y)
            self.baseline.add(edge(x, y))
        for x, y in product(group, clique):
            self.add(x, y)
            self.baseline.add(edge(x, y))

    def pad(self, group, a, size):
        for _ in range(size):
            w = self.new()
            self.block(group, w)
            self.block([a], w)

    def mark(self, name, group, h):
        self.centers[name] = group
        self.edits[name] = edge(group[0], h)
        self.weights[self.edits[name]] = self.q-1
        for x in group[1:]:
            self.weights[edge(x, h)] = self.q

    def terminal(self, name, d, b, membership):
        k = self.k
        X = [self.new() for _ in range(k if membership else k-1)]
        h = self.new()
        a = self.new() if membership else d
        self.block([a], h)
        if k == self.q:
            assert membership
            leaves = [self.new() for _ in range(k-1)]
            for leaf in leaves:
                self.block([leaf], h)
            for x in X:
                for leaf in leaves:
                    self.add(x, leaf)
                self.add(x, h)
                if x != X[0]:
                    self.baseline.update(edge(x, v) for v in leaves+[h, a])
        else:
            self.block(X, h)
            self.pad(X, a, k-self.q-1)
        self.mark(name, X, h)
        if membership:
            self.add(a, d)
            self.pad(X, d, k-2)
        for x, y in product(X, {a, b, d}):
            self.add(x, y)
        self.pad(X, b, k-1)

    def logic(self, clauses, controls, membership, raw=False):
        host = Host(clauses)
        self.next_id = host.next_id
        self.probe = host.switch[0]  # Hub 2 always needs both ties.
        blocked = {host.switch[g] for g in host.off}
        columns = host.columns.copy()
        special = {}
        for g, name in controls.items():
            # Merge the spare columns of this ring. No self-tests here.
            free = [c for c, (s, rs) in columns.items()
                    if s == 2 and all(host.owner[r] == g for r in rs)]
            rest = [r for c in free for r in columns.pop(c)[1]]
            special[rest.pop()] = name
            assert len(rest) >= 2
            columns[free[0]] = 2, rest
        for r in host.rows:
            for z in range(3):
                if edge(r, z) not in blocked:
                    self.add(r, z)
        for c, (s, rs) in columns.items():
            for z in {0, 1, 2} - {s}:
                self.add(c, z)
            for r in rs:
                self.add(c, r)
        for z, r in list(self.weights):
            if r in special and z == 0:
                self.terminal(special[r], r, z, membership)
            else:
                self.pad([z], r, self.k-2 + int(r in special and z == 1))

        if raw:
            assert self.k == 2 and not controls
            c = next(c for c, (slot, rs) in columns.items()
                     if slot == 2 and all(host.owner[r] == 0 for r in rs))
            r, w = self.new(), self.new()
            self.block([r], 0)
            self.block([w], c)
            self.add(r, c)
            self.add(r, w)
            self.pad([r], w, 1)
            self.edits[0] = edge(r, w)
            self.probe = edge(r, c)

    def rings(self, matrix, membership):
        rows, cols = (sorted({p[i] for p in matrix}) for i in (0, 1))
        controls = dict(enumerate([(0, i) for i in rows]+[(1, j) for j in cols], 1))
        ids = {v: i for i, v in controls.items()}
        clauses = [[[ids[0, i] for i in rows]]]
        clauses += [[[ids[1, j] for j in cols if (i, j) in matrix]] for i in rows]
        clauses += [[[0]] for _ in cols]
        for tests in clauses:
            options, = tests
            while len(options) > 2:
                branch = [options.pop(), options.pop()]
                options.append(len(clauses))
                clauses.append([branch])
        self.logic(clauses, controls, membership)

    def grid(self, matrix):
        k = self.k
        assert k > 2*self.q
        hubs = {}
        for name in sorted({item for ij in matrix for item in enumerate(ij)}):
            X = [self.new() for _ in range(k)]
            hubs[name] = h = self.new()
            for x in X:
                self.add(x, h)
            self.mark(name, X, h)
        for i, j in matrix:
            R, C = self.centers[0, i], self.centers[1, j]
            for a, b in product(R, C):
                self.add(a, b)
            for a in R:
                self.add(a, hubs[1, j])
            for b in C:
                self.add(b, hubs[0, i])
            for _ in range(k-2*self.q):
                c = self.new()
                for a in R+C:
                    self.add(a, c)

    def core_link(self, clauses):
        """One edit, k-1 other peers. The link realizes a (3,2)-core."""
        k = self.k
        assert k > self.q
        host = Host(clauses)
        self.next_id = host.next_id
        X = [self.new() for _ in range(k)]
        h, a = self.new(), self.new()
        self.block([a], h)
        self.block(X, h)
        self.mark(0, X, h)
        self.pad(X, a, k-self.q-1)
        blocked = {host.switch[g][1] for g in host.off}
        # Replace a spare type-2 incidence by the private input leaf.
        change, spare, *_ = [c for c, (i, rs) in host.columns.items()
                             if i == 2 and all(host.owner[r] == 0 for r in rs)]
        d = host.columns[change][1][0]
        self.probe = edge(a, d)
        self.add(a, d)
        for c, (_, rs) in host.columns.items():
            for r in rs:
                if (c, r) != (change, d):
                    self.add(spare if c == change else c, r)
            self.pad(X, c, k-2)
        for r in host.rows:
            self.pad(X, r, k-3)
        for x, y in product(X, ({a} | set(host.rows) | set(host.columns))-blocked):
            self.add(x, y)
