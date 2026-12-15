"""Powerset tests with k-plexes, cross-shore defects and asymmetric limits."""
from itertools import combinations, product
from random import Random

from check_delta import check, oracle, subsets
from defect_delta import Defects, joint, joint_cap


def case(V, bad, d, budgets=None):
    def accept(x, s):
        return budgets is None or sum(y < x for y in s) <= budgets[x]

    def legal(s):
        for x in s:
            defects = {y for y in s if (min(x, y), max(x, y)) in bad}
            if len(defects) > d or not accept(x, defects):
                return False
        return True

    a = Defects(V, bad, d, accept)
    out = oracle(V, legal)
    check(a.static(), out)
    for s in subsets(V):
        assert legal(s) == all(not f <= s for f in a.bans)
        if legal(s):
            for x in V-s:
                assert legal(s | {x}) == any(s <= y for y in a.domains[x])
    return a, out


def compare(a, b):
    p, left = a
    q, right = b
    expected = {('-', s) for s in left-right} | {('+', s) for s in right-left}
    check(joint(p, q), expected)
    k = len(expected)
    assert joint_cap(p, q, k) == expected
    if k:
        assert joint_cap(p, q, k-1) is None


if __name__ == '__main__':
    rng = Random(263)
    V = frozenset(range(4))
    cases = [case(V, e, 1) for e in subsets(list(combinations(V, 2)))]
    for p, q in product(cases, repeat=2):
        compare(p, q)
    V = frozenset(range(6))
    for i in range(120):
        def draw():
            edges = {(x, y) for x, y in combinations(V, 2)
                     if (i % 3 or x < 3 <= y) and rng.randrange(2)}
            budgets = [rng.randrange(3) for _ in V] if i % 3 == 1 else None
            return case(V, edges, rng.randrange(3), budgets)
        compare(draw(), draw())
    print('PASS. Defect batches:', len(cases)**2+120)
