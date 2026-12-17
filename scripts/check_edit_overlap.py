"""Exhaustive and seeded checks for bounded-degree joint enumeration."""
from itertools import product
from random import Random

from check_delta import subsets
from check_fiber_rank import maxima
from edit_overlap import joint, local_tables, rows
from enumerate_delta import greedy


def compare(V, r, old, new):
    all_rows = rows(V, r)
    P, Q = (maxima(V, lambda t: not any(e <= t for e in all_rows-H)) for H in (old, new))
    want = {('-', s) for s in P-Q} | {('+', s) for s in Q-P}
    result = list(joint(V, r, old, new))
    assert len(result) == len(want) and set(result) == want
    direct = {('-', s) for s in P if any(e <= s for e in old-new)}
    direct |= {('+', s) for s in Q if any(e <= s for e in new-old)}
    assert set(result[:len(direct)]) == direct
    return len(want)


def local(V, H):
    def valid(s):
        return not any(e <= s for e in H)

    prev = 1
    for A, table in local_tables(V, H):
        assert table == maxima(A, valid)
        if A:
            z = max(A)
            b = set().union(*(e for e in H if z in e and e <= A)) | {z}
            assert len(table) <= 2**len(b)*prev
        prev = len(table)
    return table


def overlap(V, H, R):
    F = local(V, H)
    M = F & maxima(V, lambda t: not any(e <= t for e in R))
    # Test the two-hop repair on the original uniform hypergraph.
    for E in R:
        near = set().union(E, *(e for e in H if e & E))
        far = V - near - set().union(*(e for e in H if e & near))
        for X in F:
            Y = greedy(lambda t: not any(e <= t for e in H), sorted(V), (X-near) | E)
            assert E <= Y and Y in F and X & far == Y & far
    return len(F), len(M)


def private():
    # Every local maximum omits one point per triple. Its common
    # completion needs one distinct guard for each omission.
    m = 3
    A = frozenset(range(3*m))
    V = frozenset(range(6*m))
    edits = {frozenset(range(3*j, 3*j+3)) for j in range(m)}
    post = {e for e in rows(V, 3) if not any({v, v+3*m} <= e for v in A)}
    old = post-edits
    for X in local(A, edits):
        J = {v+3*m for v in A-X}
        U = X | J
        assert len(J) == m
        assert rows(U, 3) <= old
        assert all(not rows(U | {v}, 3) <= post for v in V-U)
        for j in J:
            T = (U-{j}) | {j-3*m}
            assert rows(T, 3) <= post and not rows(T, 3) <= old
            assert all(not rows(T | {v}, 3) <= post for v in V-T)
            assert len((T & A)-X) == 1


if __name__ == '__main__':
    rng = Random(691)
    V = frozenset(range(4))
    count = 0
    for P, Q in product(list(subsets(rows(V, 3))), repeat=2):
        compare(V, 3, P, Q)
        count += 1
    for r in (3, 4, 5):
        V = frozenset(range(r+3))
        base = rows(V, r)
        order = sorted(base, key=sorted)
        for _ in range(60):
            P = {e for e in order if rng.randrange(5)}
            Q = P ^ set(rng.sample(order, rng.randrange(1, 7)))
            compare(V, r, P, Q)
            count += 1
            R = {frozenset(rng.sample(sorted(V), rng.randrange(1, r))) for _ in range(4)}
            overlap(V, P ^ Q, R)
    for r, m in [(3, 3), (4, 2), (5, 2)]:
        V = frozenset(range(r*m))
        H = {frozenset(range(r*i, r*(i+1))) for i in range(m)}
        R = {e-{min(e)} for e in H}
        assert overlap(V, H, R) == (r**m, (r-1)**m)
    # Two independent batches on opposite shores produce a quadratic
    # number of final local candidates, even at edit degree one.
    V = frozenset(range(12))
    base = rows(V, 3)
    P = base - {frozenset(range(i, i+3)) for i in (0, 3)}
    Q = base - {frozenset(range(i, i+3)) for i in (6, 9)}
    assert compare(V, 3, P, Q) == 18
    private()
    print(f'PASS. {count+1} snapshot pairs, 183 rank comparisons, 27 common completions.')
