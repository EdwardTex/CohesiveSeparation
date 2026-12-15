"""Compare fixed-rank tables and joint output with independent powerset oracles."""
from itertools import combinations, product
from random import Random

from check_delta import oracle, subsets
from constant_cap import uniform_cap, sparse_order, Overflow
from rank_cap import static_cap, joint_cap, matching_overflow, WideEdit


def family(V, bans):
    return oracle(V, lambda s: not any(f <= s for f in bans))


def static(V, bans, r, seed=frozenset()):
    want = {s for s in family(V, bans) if seed <= s}
    k = len(want)
    assert static_cap(V, bans, r, k, seed) == want, (V, bans, r, seed, want)
    if k:
        assert static_cap(V, bans, r, k-1, seed) is None


def compare(V, r, p, q, a, b):
    want = {('-', s) for s in a-b} | {('+', s) for s in b-a}
    k = len(want)
    assert joint_cap(V, r, p, q, k) == want
    if k <= 4:
        assert uniform_cap(V, r, p, q, k) == want
        if k:
            assert uniform_cap(V, r, p, q, k-1) is None
    if k:
        assert joint_cap(V, r, p, q, k-1) is None
    for data, diff in [(a, q), (b, p)]:
        for t in data:
            edits = [frozenset(e) for e in combinations(t, r) if frozenset(e) not in diff]
            # Exact induced matching, independent of the degree bound.
            for rows in subsets(edits):
                if not rows:
                    continue
                X = frozenset().union(*rows)
                if len(X) == r*len(rows) and all(f in rows or not f <= X for f in edits):
                    assert not matching_overflow(len(V), r, len(rows), k)


def dynamic(rng):
    V = frozenset(range(4))
    all_rows = frozenset(map(frozenset, combinations(V, 3)))
    cases = [(g, family(V, all_rows-g)) for g in subsets(all_rows)]
    for (p, a), (q, b) in product(cases, repeat=2):
        compare(V, 3, p, q, a, b)
    for _ in range(80):
        r = rng.choice([3, 4])
        V = frozenset(range(7))
        rows = set(map(frozenset, combinations(V, r)))
        p = {f for f in rows if rng.randrange(5)}
        q = p ^ set(rng.sample(sorted(rows, key=sorted), 5))
        compare(V, r, p, q, family(V, rows-p), family(V, rows-q))
    V = frozenset(range(9))
    rows = set(map(frozenset, combinations(V, 3)))
    p = rows-{frozenset(range(i, i+3)) for i in range(0, 9, 3)}
    compare(V, 3, p, rows, family(V, rows-p), {V})
    try:
        joint_cap(V, 3, p, rows, 28, local_limit=26)
    except WideEdit:
        pass
    else:
        raise AssertionError('resource failure treated as a completed search')
    assert len(joint_cap(V, 3, p, rows, 28, local_limit=27)) == 28
    assert matching_overflow(300, 3, 100, 1000)
    return len(cases)**2+81


def projections(rng):
    V = frozenset(range(5))
    triples = list(map(frozenset, combinations(V, 3)))
    for bans in subsets(triples):
        static(V, bans, 3)
    static(V, {frozenset()}, 3)
    for _ in range(160):
        n, r = rng.randrange(5, 10), rng.randrange(3, 6)
        V = frozenset(range(n))
        bans = {frozenset(row) for size in range(1, r+1) for row in combinations(V, size)
                if not rng.randrange(6 if size == r else 32)}
        static(V, bans, r, frozenset(rng.sample(range(n), rng.randrange(3))))
    # A single shore may need every point of the other as a witness.
    # Each missing column releases one private left point. The empty
    # projection requires an r-way intersection in the first merge round.
    for r in [3, 4, 5]:
        V = frozenset(range(2*r))
        B = frozenset(range(r, 2*r))
        static(V, {frozenset({i}) | (B-{i+r}) for i in range(r)}, r)
    return 2**len(triples)+164


if __name__ == '__main__':
    for size in range(6):
        for points in combinations(range(12), size):
            assert set(sparse_order(points, 12, size+1)) == set(points)
            if size:
                try:
                    sparse_order(points, 12, size)
                except Overflow:
                    continue
                raise AssertionError('missed threshold')
    rng = Random(117)
    print('Static families:', projections(rng), flush=True)
    print('PASS. Snapshot pairs:', dynamic(rng))
