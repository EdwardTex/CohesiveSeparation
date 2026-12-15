"""Materialize r-uniform records with one shared point and compare to SAT."""
from itertools import combinations, product
from random import Random

from check_delta import oracle
from rank_cap import joint_cap


def star(n, r, formula):
    d = r-1
    hub, shield = n*d, n*d+1
    petals = [frozenset(range(i*d, (i+1)*d)) for i in range(n)]
    X = frozenset(range(hub+1))
    tests = list(formula)
    if d > 2:
        tests.extend({(i, 0), (i, 1)} for i in range(n))
    V = frozenset(range(shield+1+len(tests)))
    bans = {frozenset({hub, shield})}
    for c, test in enumerate(tests, start=shield+1):
        bans.update(p | {c} for p in petals)
        bans.update((petals[i]-{i*d+b}) | {c} for i, b in test)
    q = {f for f in map(frozenset, combinations(V, r)) if all(not e <= f for e in bans)}
    p = q-{f | {hub} for f in petals}
    return V, X, p, q


def verify(n, r, formula):
    V, X, p, q = star(n, r, formula)
    hub = n*(r-1)
    assert len(q-p) == n
    assert all(a & b == {hub} for a, b in combinations(q-p, 2))
    expected = {X-{i*(r-1)+v for i, v in enumerate(f)} for f in product(range(2), repeat=n)
                if all(any(f[i] == v for i, v in test) for test in formula)}
    assert all(len(s) > r for s in expected)
    # Independent oracle tests every single-vertex extension via the actual
    # uniform edge set. Avoid quadratic comparisons of the whole down-set.
    def facets(edges):
        def ok(s):
            return all(frozenset(e) in edges for e in combinations(s, r))
        if len(V) <= 12:
            return oracle(V, ok)
        return {s for size in range(r-1, len(V)+1)
                for s in map(frozenset, combinations(V, size))
                if ok(s) and all(not ok(s | {x}) for x in V-s)}

    a, b = facets(p), facets(q)
    assert a-b == expected and b-a == {X}
    if len(V) <= 12:
        assert joint_cap(V, r, p, q, len(expected)+1) == (
            {('-', s) for s in expected} | {('+', X)})


if __name__ == '__main__':
    rng = Random(432)
    count = 0
    for n, r in [(3, 3), (2, 4), (2, 5), (2, 6)]:
        formulas = [[], [set()], [{(0, 0)}], [{(0, 0)}, {(0, 1)}]]
        formulas += [[{(i, v) for i in range(n) for v in range(2) if rng.randrange(3)}
                      for _ in range(2)] for _ in range(6)]
        for f in formulas:
            verify(n, r, f)
            count += 1
    print('PASS. Single-center batches:', count)
