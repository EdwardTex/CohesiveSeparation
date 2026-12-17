"""Exhaustive checks of critical omissions, weighted coding and digit packing."""
from itertools import product
from random import Random

from check_delta import subsets
from check_rank_stream import oracle
from mask_weight import digits, group, split, weight
from masked_pairs import minimal, masks, parameters
from rank_stream import JointStream


def check_digits(q, n, tests):
    V, old, new, X = digits(q, n, tests)
    assert parameters(V, q+1, old, new) == (1, n if tests else 0)
    assert weight(V, q+1, old, new) == (q**n if tests else 1)
    expected = {('+', X)}
    expected.update(('-', X-{i*q+v for i, v in enumerate(f)})
                    for f in product(range(q), repeat=n)
                    if all(any(f[i] == v for i, v in row) for row in tests))
    got = list(JointStream(V, q+1, old, new))
    assert len(got) == len(expected) and set(got) == expected
    return len(got)


def check_projection(V, P, Q):
    B = masks(V, P, Q)
    cases = 0
    for A in subsets(V):
        if any(e <= A for e in Q):
            continue
        H = {e for e in P if e <= A}
        if not H:
            continue
        S = oracle(A, H)
        for J in subsets(V-A):
            if not J:
                continue
            R = {e & A for e in Q if e <= A | J}
            good = {e for e in R if not any(f <= e for f in H)}
            common = S & oracle(A, R)
            for z in J:
                short = {e & A for e in Q if e <= A | (J-{z})}
                for Y in oracle(A, short):
                    for X in common:
                        if not X < Y:
                            continue
                        bad = {v for v in Y-X if not any(e <= X | {v} for e in good)}
                        for v in bad:
                            assert any(e-X == {v} for e in B[z])
                            cases += 1
    return cases


if __name__ == '__main__':
    rng = Random(20261217)
    calls = hit = codes = exceptions = 0
    for q in (2, 3, 4, 5):
        for tests in ([], [[]], [[(0, 1)]], [[(0, 0), (1, 1)], [(1, 0)]]):
            check_digits(q, 2, tests)
            calls += 1
    for n in (3, 4, 5, 6):
        V = frozenset(range(n))
        for _ in range(36):
            H = [minimal(V, 4, [e for e in subsets(V)
                                 if 2 <= len(e) <= 4 and rng.random() < .17])
                 for side in range(2)]
            hit += check_projection(V, *H)
    assert hit
    for q, p in ((2, 2), (3, 2), (5, 1)):
        for _ in range(25):
            n = 4
            clauses = [[rng.choice((-1, 1))*rng.randint(1, n)
                        for _ in range(rng.randint(0, 6))] for _ in range(5)]
            def ok(f):
                return all(any(f[abs(x)-1] == (x > 0) for x in c) for c in clauses)
            solutions = sum(map(ok, product((False, True), repeat=n)))
            short, found = split(n, clauses, 2)
            if found:
                assert solutions
                exceptions += 1
                continue
            size, tests = group(n, short, q, p)
            accepted = sum(all(any(f[i] == v for i, v in row) for row in tests)
                           for f in product(range(q), repeat=size))
            assert solutions == accepted
            codes += 1
    assert exceptions and codes
    print(f'PASS. {calls} digit instances, {hit} restorations, {codes} grouped CNFs, '
          f'{exceptions} discarded branches with a witness.')
