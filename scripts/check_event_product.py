"""Compare event triples, pair weights and the frozen-graph predictions."""
from itertools import combinations, product

from check_frozen_product import peel as events
from check_pair_classes import rows, orbit_table
from event_product import Product, peel, links, old_rise, flags


def independent(weights, k, live):
    records = {(a, b, t) for (a, b), w in weights.items() for t in range(w)}
    triples = list(rows(records, orbit_table(2, 63)))
    assert events(records, triples, k, events=True) == {e for e in records if e[:2] in live}


def local():
    total = 0
    pairs = list(combinations(range(4), 2))
    for vector in product(range(3), repeat=len(pairs)):
        weights = {e:w for e, w in zip(pairs, vector) if w}
        link = links(weights)
        live = peel(weights, link, 2)
        independent(weights, 2, live)
        stale = flags(link, live)
        for e, w in weights.items():
            if w == 1:
                post = peel(weights | {e: 2}, link, 2)
                assert old_rise(e, weights, link, stale) == bool(post-live)
                total += 1
    return total


def test(k, mode, matrix):
    p = Product(k)
    if mode == 'grid':
        p.grid(matrix)
    else:
        p.rings(matrix, mode == 'read')
    link = links(p.weights)
    base = peel(p.weights, link, k)
    assert base == p.baseline
    for mask in product((0, 1), repeat=len(p.edits)):
        active = {name for name, bit in zip(p.edits, mask) if bit}
        weights = p.weights | {p.edits[name]: 2 for name in active}
        live = peel(weights, link, k)
        hit = any((0, i) in active and (1, j) in active for i, j in matrix)
        if mode != 'grid':
            assert (p.probe in live) == hit, (k, mode, active)
        if mode != 'read':
            assert bool(live-base) == hit, (k, mode, active, len(live-base))
        if mode == "grid" or k <= 3 and len(active) in (0, 1, len(p.edits)):
            independent(weights, k, live)
        for name in active:
            def star(a):
                return {(x if y == a else y, w) for (x, y), w in weights.items()
                        if x == a or y == a}
            first, *others = p.centers[name]
            assert len(others) == k-1-(mode == 'global')
            assert all(star(first) == star(x) for x in others)
    print('PASS', mode, k, len(weights), 'pairs,', 2**len(p.edits), 'subsets')


def circuit():
    for k, op, l, r in product((2, 3, 4), ('and', 'or'), (False, True), (False, True)):
        f = [[2], [3]] if op == 'and' else [[2, 3]]
        clauses = [[[1]], f, [[0]] if l else [[]], [[0]] if r else [[]]]
        p = Product(k)
        if k == 2:
            p.logic(clauses, {0: 0}, True)
        else:
            p.core_link(clauses)
        link = links(p.weights)
        pre = peel(p.weights, link, k)
        assert pre == p.baseline and p.probe not in pre
        post = peel(p.weights | {p.edits[0]: 2}, link, k)
        answer = (l and r) if op == 'and' else (l or r)
        assert (p.probe in post) == answer, (k, op, l, r)
        assert bool(post-pre) == (k == 2 or answer)
        if k == 2:
            p = Product(2)
            p.logic(clauses, {}, False, raw=True)
            link = links(p.weights)
            pre = peel(p.weights, link, 2)
            post = peel(p.weights | {p.edits[0]: 2}, link, 2)
            assert (p.probe in pre) == answer
            assert bool(post-pre) != answer
    print('PASS 24 supplied-bit and 8 raw circuit edits, with and without other promotions')


if __name__ == '__main__':
    print('PASS local rule on', local(), 'edits')
    circuit()
    M = {(0, 0), (0, 1), (1, 1)}
    for k in range(2, 6):
        test(k, 'read', M)
        if k >= 3:
            test(k, 'global', M)
    for k in (5, 6):
        test(k, 'grid', M)
