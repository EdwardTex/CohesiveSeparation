"""Power-set checks for the sharp obstruction, code count and enumeration."""
from itertools import combinations, product
from random import Random

from check_delta import subsets
from enumerate_delta import delta, triples
from fiber_rank import Fibers, enumerate_rank, from_cnf


def maxima(V, ok):
    return {s for s in subsets(V) if ok(s) and all(not ok(s | {x}) for x in V-s)}


def compare(V, H, r, seed=frozenset()):
    got = list(enumerate_rank(V, H, r, seed))
    want = {s for s in maxima(V, lambda s: not any(e <= s for e in H)) if seed <= s}
    assert len(got) == len(want) and set(got) == want
    return want


def check(instance, explicit=False):
    V, r = instance.V, instance.rank
    H = instance.forbidden()
    for s in subsets(V):
        assert instance.face(s) == (not any(e <= s for e in H))
    facets = compare(V, H, r)
    good = {s for s in subsets(V) if instance.solution(s)}
    assert good <= facets
    if explicit:
        boxes = set(instance.boxes())
        assert all(instance.face(s) for s in boxes)
        assert facets-good <= boxes and not good & boxes
        dual = [V-b for b in boxes]
        hits = lambda t: all(t & e for e in dual)
        large = {t for t in subsets(V) if len(t) > r and hits(t)
                 and all(not hits(t-{x}) for x in t)}
        assert large == {s for s in good if len(s) > r}
    return good


def exact_rank(r):
    # Two integer polynomials differing by the product of (x-j)
    # for j=1,...,r-2. The other vertices block one test apiece.
    p = [1]
    for j in range(1, r-1):
        p = [a-j*b for a, b in zip([0]+p, p+[0])]
    groups = [{0, 1}] + [{j} for j in range(2, r)]
    labels = {i: [0]*(r-1) for i in range(r)}
    labels[0] = [max(0, z) for z in p]
    labels[1] = [max(0, -z) for z in p]
    f = Fibers(groups, labels, groups[1:], r)
    assert f.forbidden() == {f.V}
    check(f)


def different_tests():
    # The first pair agrees only at 1, the second only at 2.
    # A common failed test for both blocks would reject their union.
    model = Fibers([{0, 1}, {2, 3}], [[1, 0], [0, 1], [2, 0], [0, 1]],
                   [set(), set()], 3)
    assert model.face(model.V) and not model.forbidden()
    check(model, True)


def guarded(model):
    V = model.V
    a = len(V)
    E = frozenset(range(a, a+3))
    W = V | E | {x+3 for x in E}
    edges = {e for e in map(frozenset, combinations(W, 3))
             if model.face(e & V) and not any(x in e and x+3 in e for x in E)}
    ok, gen = triples(edges)
    got = list(delta(W, ok, gen, E))
    new = maxima(W, ok)
    old = maxima(W, lambda t: ok(t) and not E <= t)
    assert not old-new and new-old == {E | s for s in maxima(V, model.face)}
    assert len(got) == len(new-old) and set(got) == {('+', t) for t in new-old}


if __name__ == '__main__':
    different_tests()
    for r in range(3, 10):
        exact_rank(r)
    rng = Random(702)
    for i in range(160):
        r = rng.randrange(2, 8)
        V = frozenset(range(rng.randrange(3, 11)))
        H = {frozenset(rng.sample(sorted(V), rng.randint(1, min(len(V), r))))
             for _ in range(rng.randrange(15))}
        compare(V, H, r, frozenset(rng.sample(sorted(V), rng.randrange(3))))
    for r in range(3, 6):
        blocks = [{2*i, 2*i+1} for i in range(r+1)]
        coeff = {j: [j % 2] + [0]*(r-2) for j in range(2*(r+1))}
        for tests in ([], [set()], [{0, 3}], [{0}, {1}]):
            check(Fibers(blocks, coeff, tests, r), True)
    # Exercise collisions and large minimal transversals simultaneously.
    for tests in ([], [set()], [{0, 2}], [{0}, {1}]):
        f = Fibers([{0, 1}, {2, 3}, {4}, {5}],
                   [[1, 0], [0, 1], [2, 0], [0, 1], [0, 0], [0, 0]], tests, 3)
        check(f, True)
    for i in range(36):
        n, r = (5, 3) if i % 2 else (4, 4)
        formula = [{(j, rng.randrange(2)) for j in range(n) if rng.randrange(3)}
                   for _ in range(i % 5)]
        f, parts = from_cnf(n, formula, r, 1)
        result = {frozenset().union(*(parts[x] for x in s)) for s in check(f)}
        target = {frozenset(enumerate(bits)) for bits in product(range(2), repeat=n)
                  if all(set(enumerate(bits)) & c for c in formula)}
        assert result == target
        if i in (1, 3, 5):
            guarded(f)
    # Go past the small-instance fallback s <= r in the proof. Compare
    # the complete decoded list and the large dual transversals to SAT.
    for formula in ([{(0, 1), (4, 1)}, {(6, 0)}], [{(0, 1)}, {(0, 0)}]):
        model, parts = from_cnf(7, formula, 3, 1)
        assert len(model.blocks) > model.rank
        result = {frozenset().union(*(parts[x] for x in s)) for s in check(model, True)}
        want = {frozenset(enumerate(bits)) for bits in product(range(2), repeat=7)
                if all(set(enumerate(bits)) & clause for clause in formula)}
        assert result == want
    print('PASS. Ranks 3–9 sharp, 160 recursive searches, 19 box families, '
          '38 CNFs, 3 guarded insertions.')
