"""Exact recovery with a fixed menu of binary peeling queries."""
from functools import cache
from itertools import combinations, product
from math import inf

from check_probe_channels import support_host


def optimum(rows, truth, rounds):
    """Minimax over *all* simultaneous choices at each transcript."""
    idx = range(len(rows[0]))
    subsets = [s for j in range(1, len(idx)+1) for s in combinations(idx, j)]

    @cache
    def solve(group, left):
        if len({truth[x] for x in group}) == 1:
            return 0
        if not left:
            return inf
        best = inf
        for s in subsets:
            if len(s) >= best:
                break
            pieces = {}
            for x in group:
                pieces.setdefault(tuple(rows[x][i] for i in s), []).append(x)
            if len(pieces) > 1:
                best = min(best, len(s)+max(solve(tuple(g), left-1)
                                            for g in pieces.values()))
        return best

    return solve(tuple(range(len(rows))), rounds)


def augment(rows, truth):
    return ([row + (p or b, p and b) for row, p in zip(rows, truth) for b in (0, 1)],
            (0, 1)*len(rows))


def transfer():
    # Arbitrary menus, including inconsistent tables with infinite cost.
    for rows in product(list(product(range(2), repeat=2)), repeat=3):
        for p in list(product(range(2), repeat=3))[1:-1]:
            table = augment(rows, p)
            for rounds, extra in ((1, 2), (4, 1)):
                assert optimum(*table, rounds) == optimum(rows, p, rounds)+extra


def tree_cost(d, r):
    a, t = divmod(d, r)
    return (r+t)*2**a-r


def rounds_check():
    for d in range(1, 4):
        rows = list(product(range(2), repeat=2**d-1))

        def last(row):
            i = 0
            for _ in range(d-1):
                i = 2*i+1+row[i]
            return row[i]

        p = list(map(last, rows))
        table = augment(rows, p)
        for r in range(1, d+2):
            assert optimum(rows, p, r) == tree_cost(d, r)
            assert optimum(*table, r) == tree_cost(d, r) + 1 + (r <= d)


def rail_check():
    for mid in product(range(2), repeat=6):
        g = (0, *mid, 1)
        for u in range(64):
            tracks = [(u >> (2*i)) & 3 for i in range(3)]
            bad = 3 in tracks
            full = 0 not in tracks
            s = sum(1 << i for i, t in enumerate(tracks) if bad or (full and t & 2))
            # Dual-rail positive DNF on all masks, including non-words.
            out = bad or (full and any(y and all(t & (1 << (x >> i & 1))
                                       for i, t in enumerate(tracks)) for x, y in enumerate(g)))
            assert out == g[s]


def physical():
    # Bit one is the missing edge of the only possible K5.
    actual = support_host([[1], [1, 2], [3]], marker=True)
    b = (0, 0, 1, 1)
    assert optimum(actual, b, 1) == 3
    assert optimum(actual, b, 2) == 2


if __name__ == '__main__':
    transfer()
    rail_check()
    rounds_check()
    physical()
    print('PASS. Fixed, adaptive, parallel, malformed words and physical K5.')
