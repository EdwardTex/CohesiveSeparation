"""Exact optional-record budget for induced Hypercore and simplex support.

The raw host keeps the two kinds of local padding symbolic. Separate
expansion steps allow verification without writing a huge polynomial host.
"""
from itertools import combinations, count, product
from math import comb, isqrt

from bipartite_gates import contact_network, incidence
from causes import choices


def tests(m, k):
    """Build the lower bound circuit before the adversary chooses its k inputs.

    A block contains a quadratic code for each index outside it and one
    common flag set. The circuit ORs the conjunctions yielded by terms().
    """
    assert k >= 2 and m >= (2*k+2)**3
    u = 1
    while (u+1)**3 <= m:
        u += 1
    p = u+1
    while any(p % j == 0 for j in range(2, isqrt(p)+1)):
        p += 1
    width = (2*k-1)*p+k+1
    assert (k+1)*width <= m and p**3 > m
    for a in range(0, (k+1)*width, width):
        block = set(range(a, a+width))
        flag = set(range(a+width-k-1, a+width))
        words = {}
        for i in range(m):
            if i in block:
                continue
            b, c, d = i % p, i//p % p, i//(p*p)
            words[i] = {a+x*p+(b+c*x+d*x*x) % p for x in range(2*k-1)}
        yield block, flag, words


def terms(m, k):
    for _, flag, words in tests(m, k):
        for i, code in words.items():
            yield {i} | code
        for i, j in combinations(words, 2):
            yield {i, j} | flag



def facets(vertices, r):
    return {frozenset(g) for g in combinations(sorted(vertices), r)}


def cofactors(asks, m, q):
    """Copy the circuit for all assignments of the q shared inputs."""
    assert len(asks) > m and not any(asks[1:m+1])
    net = [[] for _ in range(m-q+1)]
    outputs = []
    for mask in range(1 << q):
        loc = {j: j-q for j in range(q+1, m+1)}
        for i in range(len(asks)):
            if i not in loc:
                loc[i] = len(net)
                net.append([])
        for i, gate in enumerate(asks):
            net[loc[i]] = [[loc[j] for j in clause] for clause in gate]
        for i in range(q):
            net[loc[i+1]] = [] if mask >> i & 1 else [[]]
        outputs.append(loc[0])
    net[0] = [[outputs[-1]]]
    return [row+[[0]] for row in net], outputs


def regular(ids, r, k, owner):
    """An r-partite k-regular block attached at one point."""
    rows = [[next(ids) for _ in range(k)] for _ in range(r)]
    rows[0][0] = owner
    for u, t in product(range(k), repeat=2):
        yield frozenset([rows[0][u], rows[1][t], *(v[u] for v in rows[2:])])


def protect(ids, e, h):
    """Transversal r-sets in r+1 equal parts. Only e uses no fresh point."""
    rows = [[x]+[next(ids) for _ in range(h-1)] for x in sorted(e)]
    rows.append([next(ids) for _ in range(h)])
    for group in combinations(rows, len(e)):
        for f in product(*group):
            yield frozenset(f)


class RankHost:
    def fresh(self, n):
        return [next(self.ids) for _ in range(n)]

    def __init__(self, r, s, m, c, t, variables, clauses, *, patterns=None):
        assert r >= 3 and 0 <= s < r and variables >= m >= 1
        self.ids = count()
        self.r, self.m = r, m
        self.root = self.fresh(s)
        # Input masks specify a prescribed overlap up to vertex renaming.
        if patterns is None:
            q = min(m, (r-s).bit_length())
            traces = list(range(1, 1 << q))
            for j in range(q):
                traces.extend([1 << j]*(r-s-(1 << (q-1))))
        else:
            traces = list(patterns)
            q = max(traces).bit_length()
            assert 1 <= q <= min(m, (r-s).bit_length())
            assert set(traces) == set(range(1, 1 << q))
            assert all(sum(b >> i & 1 for b in traces) == r-s for i in range(q))
        self.q = q
        self.cells = dict(zip(self.fresh(len(traces)), traces))
        self.center = set(self.root) | set(self.cells)
        self.keys = [frozenset(self.root + [v for v, b in self.cells.items() if b >> i & 1])
                     for i in range(q)]
        self.keys.extend(frozenset(self.root+self.fresh(r-s)) for _ in range(m-q))
        self.extra = []
        self.raw = set()
        self.logical = set()
        self.path = []
        self.core(c)
        self.selector(variables, clauses)
        self.simplex(t)
        self.bundles = [frozenset([e]) if i < q else frozenset([e, self.extra[i-q]])
                        for i, e in enumerate(self.keys)]
        optional = set().union(*self.bundles)
        assert len(optional) == 2*m-q and optional.isdisjoint(self.raw)
        assert all(len(e) == r for e in self.raw | optional)
        assert all(set(self.root) <= e for e in optional)
        self.high = max(3, len(set().union(*self.raw, *optional)))
        self.solid = self.raw-self.logical-self.wires

    def core(self, asks):
        r, q, m = self.r, self.q, self.m
        gates, rest = cofactors(asks, m, q)
        rows = [[0]*q+[rest[(1 << q)-1-b]] for b in self.cells.values()]
        edges, keys, marks, _, ext = contact_network(gates, range(1, m-q+1), 3, 3, rows)
        loc = dict(zip(ext, self.cells))
        pad = self.root[:r-2]
        self.pad = frozenset(pad+self.fresh(r-2-len(pad)))
        self.permanent = set(self.root) | set(self.pad)
        if len(self.root) == r-1:
            for u, _ in keys:
                loc[u] = self.root[-1]
        for v in sorted(set().union(*edges)-loc.keys()):
            loc[v], = self.fresh(1)

        def lift(e):
            return self.pad | frozenset(loc[v] for v in e)

        self.extra = list(map(lift, keys))
        self.wires = set(map(lift, edges-set(keys)))
        self.raw.update(self.wires)
        self.core_probe = loc[marks[0]]
        self.need = {v: 3 for v in set(loc.values())-self.center}
        for v, b in self.cells.items():
            base = comb(len(self.center)-1, r-1)-b.bit_count()
            self.need[v] = base+q+1

    def selector(self, n, clauses):
        if any(not c for c in clauses):
            n += 1
            clauses = [[n], [-n]]
        groups = choices(n, clauses)
        true = []
        for i, e in enumerate(self.keys):
            true.append(next(v for v in sorted(e) if v not in self.root and
                             (i >= self.q or self.cells[v] == 1 << i)))
        mandatory = set().union(*self.keys)-set(true)
        groups += [[0]]*max(0, self.r+2-len(groups)-len(mandatory))
        self.target = len(groups)+len(mandatory)
        names = {v: (i, 0) for i, v in enumerate(sorted(mandatory))}
        for i, group in enumerate(groups):
            for j, lit in enumerate(group):
                v = true[i] if i < self.m and j == 0 else next(self.ids)
                names[v] = len(mandatory)+i, lit
        self.selector_points = set(names)
        allowed = set()
        for tag in combinations(names, self.r):
            parts, lits = zip(*(names[v] for v in tag))
            if len(set(parts)) == self.r and not any(t and -t in lits for t in lits):
                allowed.add(frozenset(tag))
        assert set(self.keys) <= allowed
        assert facets(self.center, self.r) <= allowed
        self.raw.update(allowed-set(self.keys))

    def simplex(self, t):
        edges, keys, marks, _ = incidence([row+[[0]] for row in t], range(1, self.m+1), 3, 3)
        vertices = sorted(set().union(*edges))
        v = dict(zip(vertices, self.fresh(len(vertices))))
        h = next(self.ids)
        a = frozenset(self.fresh(self.r-2))
        self.spokes = {a | {h, v[u]} for u in vertices}
        self.truss_probe = a | {h, v[marks[0]]}
        self.logical.update(self.spokes)
        for u, w in edges:
            self.raw.update(facets(a | {h, v[u], v[w]}, self.r))
        for start, (u, w) in zip(self.keys, keys):
            end = a | {v[u], v[w]}
            seq = sorted(start)+self.fresh(self.r)+sorted(end)
            chain = [frozenset(seq[i:i+self.r]) for i in range(2*self.r+1)]
            for prev, cur in zip(chain, chain[1:]):
                self.raw.update(facets(prev | cur, self.r)-{start})
                self.logical.add(cur)
                self.raw.update(facets(cur | {next(self.ids)}, self.r))
            self.path.append(chain)

    def snapshot(self, mask):
        return self.raw.union(*(b for i, b in enumerate(self.bundles) if mask >> i & 1))

    def expand_simplex(self, height=None):
        """Return additional fixed records. A smaller height needs a separate cap proof."""
        h = self.high if height is None else height
        assert h >= 3
        ids = count(1+max(set().union(*self.snapshot(-1))))
        extra = set()
        for f in self.logical:
            extra.update(protect(ids, f, 2))
        pins = self.solid.copy()
        for e in self.keys:
            for _ in range(h):
                pins.update(facets(e | {next(ids)}, self.r)-{e})
        for f in pins:
            extra.update(protect(ids, f, h))
        return extra-self.raw

    def expand_degrees(self, prior):
        """Use after all support padding. Generator for the final degree blocks."""
        full = self.snapshot(-1) | prior
        points = set().union(*full)
        k = 1+max(len(full), max(self.need.values()))
        ids = count(1+max(points))
        for v in sorted(points):
            if v not in self.need:
                yield from regular(ids, self.r, k if v in self.permanent else k-1, v)
                continue
            for _ in range(k-self.need[v]):
                leaves = [next(ids) for _ in range(self.r-1)]
                yield frozenset([v]+leaves)
                for z in leaves:
                    yield from regular(ids, self.r, k, z)


class FixedTarget(RankHost):
    """Size r+2. Terms are one leaf or a pair across the specified cut."""

    def __init__(self, r, m, c, t, cut, relation):
        assert 0 <= cut <= m
        self.relation = list(relation)
        for e in self.relation:
            assert (len(e) == 1 and 0 <= e[0] < m) or (
                len(e) == 2 and 0 <= e[0] < cut <= e[1] < m)
        super().__init__(r, r-1, m, c, t, m, [])

    def selector(self, n, clauses):
        self.target = self.r+2
        self.selector_points = set().union(*self.keys)
        for term in self.relation:
            scope = set().union(*(self.keys[i] for i in term))
            scope.update(self.fresh(3-len(term)))
            self.selector_points.update(scope)
            self.raw.update(facets(scope, self.r)-set(self.keys))
