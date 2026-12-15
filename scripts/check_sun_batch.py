"""Materialize only physical r-records. Compare both full families to SAT."""
from itertools import combinations, product
from random import Random

from check_delta import check, oracle, subsets
from net_delta import paired_cover, triple_joint


def batch(n, r, formula):
    # Literal 2*i+b sets variable i to b. Guards forbid including an
    # anchor, or require all included literals to avoid one clause.
    literals = frozenset(range(2*n))
    axes = frozenset(range(2*n, 2*n+r-2))
    base = axes | literals
    first = len(base)
    protect = {first+i: x for i, x in enumerate(sorted(axes))}
    block = {first+len(axes)+i: c for i, c in enumerate(formula)}
    V = base | protect.keys() | block.keys()
    petals = [frozenset([2*i, 2*i+1]) for i in range(n)]

    def accept(e):
        if any(protect[z] in e for z in e & protect.keys()):
            return False
        for z in e & block.keys():
            if block[z] & e or any(p <= e for p in petals):
                return False
        return True

    new = {f for f in map(frozenset, combinations(V, r)) if accept(f)}
    return V, base, axes, new-{p | axes for p in petals}, new


def verify(n, r, formula):
    V, base, axes, p, q = batch(n, r, formula)
    assert len(q-p) == n and not p-q
    assert set.intersection(*map(set, q-p)) == axes
    assert all(u & v == axes for u, v in combinations(q-p, 2))
    # Construct the entire down-set by starting with all small faces.
    def facets(data):
        bad = [f for f in map(frozenset, combinations(V, r)) if f not in data]
        return oracle(V, lambda s: all(not f <= s for f in bad))

    a, b = facets(p), facets(q)
    sheets = {axes | {2*i+v for i, v in enumerate(bits)}
              for bits in product((0, 1), repeat=n)}
    losses = {s for s in sheets if all(s & c for c in formula)}
    assert a-b == losses and b-a == {base}
    assert all(len(s) > r for s in a-b)
    if r == 3:
        check(triple_joint(V, p, q), {('+', base)} | {('-', t) for t in losses})


def mixed(rng):
    def family(V, data):
        return oracle(V, lambda s: all(frozenset(t) in data for t in combinations(s, 3)))

    def compare(V, p, q, left, right):
        out = {('+', t) for t in right-left} | {('-', t) for t in left-right}
        check(triple_joint(V, p, q), out)

    V = frozenset(range(4))
    cases = [(p, family(V, p)) for p in subsets(list(map(frozenset, combinations(V, 3))))]
    for (p, a), (q, b) in product(cases, repeat=2):
        compare(V, p, q, a, b)
    V = frozenset(range(7))
    all_edges = set(map(frozenset, combinations(V, 3)))
    for _ in range(120):
        p = {e for e in all_edges if rng.randrange(4)}
        pair = frozenset(rng.sample(range(7), 2))
        edit = {e for e in all_edges if pair <= e and rng.randrange(4)}
        assert len({face for _, face in paired_cover(edit)}) <= 3
        q = p ^ edit
        compare(V, p, q, family(V, p), family(V, q))
    return len(cases)**2+120


if __name__ == '__main__':
    rng = Random(491)
    trials = 0
    for r in (3, 4, 5):
        for clauses in ([], [set()], [{0}, {1}], [{0, 1}], [{2, 3}, {4}]):
            verify(3, r, clauses)
            trials += 1
    for _ in range(45):
        formula = [{a for a in range(6) if not rng.randrange(3)}
                   for _ in range(rng.randrange(1, 4))]
        verify(3, rng.choice((3, 4)), formula)
        trials += 1
    print('Rank-three mixed batches:', mixed(rng))
    print('PASS. Uniform sunflower batches:', trials)
