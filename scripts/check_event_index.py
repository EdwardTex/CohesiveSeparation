"""Check the fixed-graph online index against full recomputation."""
from collections import Counter
from itertools import combinations, product
from random import Random

from event_index import Index, neighborhoods
from event_product import Product, edge, links, peel

stats = Counter()


def verify(idx, x, h, r):
    k = idx.k
    weights = idx.weights
    full = links(weights)
    pre = peel(weights, full, k)
    weights[edge(x, h)] += 1
    post = peel(weights, full, k)
    predicted, reason = idx.update(x, h, r)
    assert predicted == bool(post-pre), (x, h, r, k, idx.q, reason, weights, post-pre)
    assert idx.saved == neighborhoods(idx.n, post)
    stats[reason] += 1
    return predicted


def choices(idx):
    rows = [frozenset((v, idx.matrix[x][v]) for v in adj)
            for x, adj in enumerate(idx.adj)]
    t = 0 if idx.k <= idx.q else idx.k - (idx.k <= 2*idx.q)
    for e, w in idx.weights.items():
        if w+1 < idx.q:
            continue
        for x, h in (e, e[::-1]):
            target = rows[x] - {(h, w)} | {(h, w+1)}
            peers = [i for i, row in enumerate(rows) if row == target]
            if len(peers) >= t:
                yield x, h, peers


def small():
    for vector in product(range(3), repeat=6):
        w = {e:v for e, v in zip(combinations(range(4), 2), vector) if v}
        for x, h, _ in choices(Index(4, w, 2)):
            verify(Index(4, w, 2), x, h, None)


def paired(q, k):
    # Independent row and column groups, plus two nonadjacent hubs.
    R, C = range(k), range(k, 2*k)
    h, g = 2*k, 2*k+1
    for l, r in product((1, q), repeat=2):
        weights = {edge(a, b): 1 for a in R for b in C}
        for group, own, other, arm in [(R, h, g, l), (C, g, h, r)]:
            for a in group:
                weights[a, own] = q-int(a == group[0])
                weights[a, other] = arm
        for side in (0, 1):
            idx = Index(g+1, weights, k, q)
            order = [(R[0], h, R[1]), (C[0], g, C[1])][::1-2*side]
            result = [verify(idx, *e) for e in order]
            if k == 2*q and l == r == 1:
                assert result == [False, True]


def templates(k):
    # Exhaust five classes with all three necessary cross pairs present.
    # The two marks are representatives of different independent groups.
    groups = [range(k), range(k, 2*k), [2*k], [2*k+1], [2*k+2]]
    order = [(0, 2*k, 1), (k, 2*k+1, k+1)]
    cross = [(0, 1), (0, 3), (1, 2)]
    optional = [(2, 3)]+[(i, 4) for i in range(4)]
    for arms in product((1, 2), repeat=3):
        for rest in product(range(3), repeat=5):
            cells = dict(zip(cross+optional, arms+rest))
            cells[0, 2] = cells[1, 3] = 2
            w = {(x, y): val for (i, j), val in cells.items() if val
                 for x, y in product(groups[i], groups[j])}
            for x, h, _ in order:
                w[x, h] = 1
            for steps in (order, order[::-1]):
                idx = Index(2*k+3, w, k)
                for step in steps:
                    verify(idx, *step)


def streams(rng, rounds):
    for _ in range(rounds):
        q = rng.choice((2, 2, 3, 4))
        k = rng.randint(q, 2*q+1)
        w = {}
        n = 0
        groups = []
        for _ in range(rng.randint(3, 6)):
            size = rng.choice((1, 1, k-1, k, k+1))
            group = list(range(n, n+size))
            n += size
            for other in groups:
                if rng.random() < 0.47:
                    m = rng.choice((1, 1, q-1, q))
                    for a, b in product(group, other):
                        w[b, a] = m
            groups.append(group)
        # Start from rich classes with randomly missing top records.
        for group in groups:
            if len(group) < k:
                continue
            for _ in range(2):
                a = rng.choice(group)
                es = [e for e in w if a in e]
                if es:
                    e = rng.choice(es)
                    for b in group:
                        f = edge(b, e[1] if a == e[0] else e[0])
                        w[f] = q+int(k % 2)
                    w[e] -= 1
        idx = Index(n, w, k, q)
        for _ in range(10):
            moves = list(choices(idx))
            if not moves:
                break
            x, h, peers = rng.choice(moves)
            verify(idx, x, h, rng.choice(peers) if peers else None)


def circuits():
    # Only the root is marked. A true input requires it. A false one is disabled.
    for k, left, right in product((3, 4), (False, True), (False, True)):
        p = Product(k, 3)
        clauses = [[[1]], [[2], [3]], [[0]] if left else [[]], [[0]] if right else [[]]]
        if k == 3:
            p.logic(clauses, {0: 0}, True)
        else:
            p.core_link(clauses)
        table = links(p.weights)
        assert peel(p.weights, table, k) == p.baseline
        live = peel(p.weights | {p.edits[0]: 3}, table, k)
        assert (p.probe in live) == (left and right)
        if k == 4:
            assert bool(live-p.baseline) == (left and right)


def hosts():
    for k, q, mode in [(3, 3, 'read'), (4, 3, 'read'), (4, 3, 'global'),
                       (7, 3, 'grid'), (8, 3, 'grid')]:
        p = Product(k, q)
        M = {(0, 0)}
        if mode == 'grid':
            p.grid(M)
        else:
            p.rings(M, mode == 'read')
        link = links(p.weights)
        base = peel(p.weights, link, k)
        assert base == p.baseline
        for mask in product(range(2), repeat=2):
            active = {name for name, bit in zip(p.edits, mask) if bit}
            weights = p.weights | {p.edits[name]: q for name in active}
            live = peel(weights, link, k)
            if mode != 'grid':
                assert (p.probe in live) == all(mask)
            if mode != 'read':
                assert bool(live-base) == all(mask)


if __name__ == '__main__':
    small()
    print('PASS. Four vertices, both marks', sum(stats.values()))
    for q in range(2, 6):
        for k in range(q+1, 2*q+1):
            paired(q, k)
    assert stats['key'] > 0
    for k in (3, 4):
        templates(k)
        print('PASS. 1,944 five-class templates, both orders, quota', k)
    streams(Random(8899), 3000)
    print('PASS. Physical edits', sum(stats.values()), dict(stats))
    hosts()
    circuits()
    print('PASS. Five hosts and eight circuits with new multiplicity three')
