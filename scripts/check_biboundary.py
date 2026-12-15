"""Exhaust the 4x4 board up to relocating the edited cell."""
from collections import Counter
from itertools import combinations, product
from random import Random

from bipartite_updates import OneBirth

from check_bipartite import adj, core
from check_caps import labels, butterflies


def concepts(H, n):
    def cols(X):
        return frozenset(j for j in range(n) if all((i,j) in H for i in X))
    out = set()
    for mask in range(1 << n):
        Y = cols({i for i in range(n) if mask >> i & 1})
        X = frozenset(i for i in range(n) if all((i,j) in H for j in Y))
        out.add((X, Y))
    return out


def test(n):
    e = (0, 0)
    rest = sorted(set(product(range(n), repeat=2))-{e})
    squares = [set(product(r,c)) for r in combinations(range(n),2)
               for c in combinations(range(n),2)]
    total = Counter()
    for mask in range(1 << len(rest)):
        G = {p for i,p in enumerate(rest) if mask >> i & 1}
        H = G | {e}
        L, R = adj(G)
        X, Y = R[0], L[0]
        A, B = concepts(G,n), concepts(H,n)
        births, lost = len(B-A), len(A-B)
        total[births, lost] += 1
        all_cells = set(product(X,Y))
        w = len(G & all_cells)
        assert (births == 1) == (all_cells <= G)
        old = [f for f in squares if f <= G]
        new = [f for f in squares if f <= H]
        before, after = labels(G, old), labels(H, new)
        raw = Counter(e for f in old for e in f)
        def flag(k):
            return any(before[p] < k <= after[p] for p in G)
        if births == 1:
            zone = (set(product(X|{0}, Y|{0}))-{e})
            assert after[e] == w
            assert any(before[p] != after[p] for p in G) == any(
                before[p] < w for p in zone if 0 in p)
            for k in range(1,w+2):
                assert flag(k) == (k <= w and any(before[p] < k for p in zone))
                if not lost and (k <= 8 or k == 10):
                    assert flag(k) == (k <= w and any(raw[p] < k for p in zone if 0 in p))
            for a,b in product(range(1,n+1),repeat=2):
                assert (core(G,a,b) != core(H,a,b)) == (
                    a <= len(Y)+1 and b <= len(X)+1 and (a > len(Y) or b > len(X)))
        if births <= 3 and not lost:
            rich = any(raw[0,c] >= 2 for c in Y) and any(raw[i,0] >= 2 for i in X)
            assert flag(2) == (w >= 2 and not rich)
    print('PASS.', sum(total.values()), 'boards;', len(total), 'birth/loss pairs')


def streams():
    rng = Random(617)
    updates = hits = 0
    for _ in range(100):
        n = 7
        pool = set(product(range(n), repeat=2))
        cells = {e for e in sorted(pool) if rng.random() < .25}
        tasks = [OneBirth(n, n, cells, k) for k in (None, 1, 2, 3, 9, 10, 11)]
        old = labels(cells, butterflies(cells))
        while True:
            left, right = adj(cells)
            choices = [(x,y) for x,y in sorted(pool-cells)
                       if all(p in cells for p in product(right[y], left[x]))]
            if not choices:
                break
            key = rng.choice(choices)
            cells.add(key)
            after = labels(cells, butterflies(cells))
            for algo in tasks:
                k = algo.threshold
                truth = any(old[e] != after[e] if k is None else old[e] < k <= after[e] for e in old)
                assert algo.insert(*key) == truth
                hits += truth
                updates += 1
            old = after
    assert 0 < hits < updates
    print('PASS.', updates, 'stream answers;', hits, 'positive')


if __name__ == '__main__':
    test(4)
    streams()
