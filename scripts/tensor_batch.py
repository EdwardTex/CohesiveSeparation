"""Exact reference for docs/TENSOR-BATCH.md, using small direct products.

Boxes are materialized. Block work runs eagerly, publication is delayed.
The small two-colour identity checks the algebra, not the asymptotic cost.
"""
from collections import Counter, defaultdict
from itertools import product

from couple_index import CoupleIndex, clean
from fork_index import subsets


def dictionary(alphabet, cap):
    """Greedy distinct sums for subsets up to cap."""
    weights, table = {}, {0: frozenset()}
    for f in alphabet:
        extend = {a: s | {f} for a, s in table.items() if len(s) < cap}
        bad = {b-a for a in extend for b in table}
        w = next(i for i in range(len(bad)+1) if i not in bad)
        weights[f] = w
        table.update({a+w: s for a, s in extend.items()})
    return weights, table


def boxes(points, f, born, mask):
    """Partition ordered queries, allowing repetitions off the query domain."""
    marked = set().union(*mask)-f
    parts = defaultdict(set)
    for x in points-f:
        key = (tuple(x in c for c in born), frozenset({x} & marked))
        parts[key].add(x)
    for block in product(parts.values(), repeat=len(f)):
        reps = [next(iter(s)) for s in block]
        for i in range(len(f)):
            test = f | set(reps[:i]+reps[i+1:])
            if not any(test <= c for c in born) or any(g <= test for g in mask):
                break
        else:
            yield block


class Batch(CoupleIndex):
    def __init__(self, points, base, p, k, d, width, cap):
        super().__init__(points, base, p, k, d)
        deg = Counter(x for f in base for x in f)
        self.heavy = {x for x in points if deg[x] >= width}
        self.width = width
        self.weights, self.table = dictionary(set(subsets(points, p))-base, cap)
        self.pending, self.filling = [], []
        self.visible, self.next_block = Counter(), Counter()
        self.hits = Counter()

    def step(self, e):
        self.start(e)
        if e <= self.heavy:
            key = tuple(sorted(e))
            score = self.visible[key]
            self.hits['published hits'] += bool(score)
            score += sum(self.weights[f] for f in self.pending+self.filling
                         if not f & e and clean(self.base, self.p, e, f))
            neighbors = self.table[score]
            mask = self.recover_mask(e, neighbors)
            self.hits['heavy'] += 1
            self.hits['repair'] += len(mask-neighbors)
        else:
            mask = frozenset().union(*(self.direct(e, t) for t in range(1, self.p+1)))
            self.hits['light'] += 1
        born = self.decode(e, mask)
        self.filling.append(e)
        for box in boxes(self.heavy, e, born, mask):
            for key in product(*box):
                self.next_block[key] += self.weights[e]
        if len(self.filling) == self.width:
            if self.pending:
                self.visible.update(self.waiting)
            self.waiting, self.next_block = self.next_block, Counter()
            self.pending, self.filling = self.filling, []
        return born, mask


def mul(a, b):
    c = Counter()
    for (u, v), x in a.items():
        for (w, z), y in b.items():
            if v == w:
                c[u, z] += x*y
    return c


def tr(a):
    return {(v, u): x for (u, v), x in a.items()}


def contraction(rows, codes):
    """Return the three-array by differentiating at zero dual input."""
    A, B = defaultdict(Counter), defaultdict(Counter)
    n = len(rows[0][0])
    for (u, v, w), (x, d) in zip(rows, codes, strict=True):
        y, z = x+d, x+2*d
        for i in range(n):
            A[x][('i', i), ('y', y)] = u[i]
            A[x][('z', z), ('k', i)] = w[i]
            B[i][('y', y), ('z', z)] = v[i]
    for a in [*A.values(), *B.values()]:
        a.update(tr(a))

    # Two swap forms for each pair of groups. Missing colours are zero.
    ans = Counter()
    for a, b in product(range(0, max(A)+1, 2), range(0, n, 2)):
        for terms in (((a, b, 1), (a+1, b+1, -1)),
                      ((a, b+1, 1), (a+1, b, 1))):
            P = Counter()
            for x, j, s in terms:
                for key, value in mul(A[x], B[j]).items():
                    P[key] += s*value
            G = {key: 2*v for key, v in tr(P).items()}
            for x, j, s in terms:
                if j >= n:
                    continue
                grad = mul(tr(A[x]), G)
                for i, k in product(range(n), repeat=2):
                    u, v = ('i', i), ('k', k)
                    ans[i, j, k] += s*(grad[u, v]+grad[v, u])
    assert all(v % 4 == 0 for v in ans.values())
    return {key: v//4 for key, v in ans.items()}
