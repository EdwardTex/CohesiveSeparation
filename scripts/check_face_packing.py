"""Exhaust small active families and recompute promotions from physical records."""
from collections import Counter
from functools import cache
from itertools import combinations, count, product
from math import comb

from check_face_branch import subsets
from check_face_shadow import HostFaces, cliques
from check_face_thresholds import check_host
from check_face_width import check_promotion, encode, powerset, width


@cache
def packing(n, m, d, u):
    # Branch on omitted rows only. Check the load on every d-subset.
    blocks = list(subsets(range(n), m))
    cells = [list(subsets(row, d)) for row in blocks]
    load = Counter()
    best = []

    def search(start, chosen):
        if len(chosen) > len(best):
            best[:] = chosen
        for i in range(start, len(blocks)):
            if len(chosen)+len(blocks)-i <= len(best):
                break
            if all(load[x] < u for x in cells[i]):
                load.update(cells[i])
                search(i+1, chosen+[blocks[i]])
                load.subtract(cells[i])

    search(0, [])
    return frozenset(best)


@cache
def bounds(d, q, k):
    a = next(t for t in count(1) if comb(q+t, q) >= k)
    m = d+q
    n = m+a
    K, T = comb(q+a, q), comb(n, m)
    u = K-k
    price = k
    for j in range(q+1, m+1):
        price = ((j+a)*price+j-1)//j
    assert price*K >= T*k
    if (a+1)*u <= K:
        saved = len(packing(n, m, d, u))
        if a*u <= q:
            assert saved == u
        price = max(price, T-saved)
    return n, T, price, u


def exhaustive():
    checked = larger = 0
    for N, m in [(6, 2), (5, 3), (5, 4)]:
        blocks = list(subsets(range(N), m))
        for size in range(2, len(blocks)+1):
            for rows in combinations(blocks, size):
                used = frozenset.union(*rows)
                for d in range(m):
                    # Only d-sets actually occurring in rows must be supported.
                    degrees = Counter(x for row in rows for x in subsets(row, d))
                    for k in range(2, min(degrees.values())+1):
                        n, T, price, u = bounds(d, m-d, k)
                        assert len(used) >= n and size >= price
                        if len(used) == n:
                            assert len(degrees) == comb(n, d)
                        if not u:
                            for j in range(m+1):
                                assert len({x for row in rows for x in subsets(row, j)}) >= comb(n, j)
                            if d and size == T:
                                assert len(used) == n
                                assert set(rows) == set(subsets(used, m))
                        checked += 1
                        larger += len(used) > n
    print(f'PASS. {checked:,} supported cases including {larger:,} above minimum ground size.')


def omissions(k):
    # Describe the complements of the omitted rows without reading the Lean tables.
    if k == 4:
        return [{0, 1}, {0, 2}, {3, 4}, {3, 5}]
    if k == 7:
        return [{x, y, 5 if (x-y) % 5 in (1, 4) else 6}
                for x, y in combinations(range(5), 2)]
    if k == 8:
        return [{i, (i+1) % 7, (i+3) % 7} for i in range(7)]
    return []


def recover_packing(d, q, k, expected):
    m = d+q
    n, T, price, u = bounds(d, q, k)
    points = frozenset(range(n))
    removed = {points-x for x in omissions(k)}
    if removed:
        assert all(sum(x <= row for row in removed) <= u for x in subsets(points, d))
    else:
        removed = packing(n, m, d, u)
    rows = set(subsets(points, m))-removed
    assert len(rows) == price == expected
    p = m+1
    anchor = frozenset(range(n, n+p))
    family = {x for row in rows for x in powerset(row)}
    assert width(points, family) <= p
    records = encode(anchor, points, family)
    old = cliques(records-{anchor}, p, p+m)
    new = cliques(records, p, p+m)
    assert not new[p+m+1]
    for j in range(m+1):
        delta = new[p+j]-old[p+j]
        assert delta == {anchor | x for x in family if len(x) == j}
        if not u:
            assert len(delta) == comb(n, j)
    assert all(sum(anchor | x <= t for t in new[p+m]) >= k for x in subsets(points, d))
    print(f'PASS. d={d}, q={q}, k={k}, {T} possible rows, {T-price} omissions, {price} retained.')


def adjacent(k):
    c = (k+1)//2
    e = frozenset([0, 1])
    check_promotion(3, 4, 5, k, 3, comb(k+1, 2), set(subsets(range(k+1), 2)))
    parts = [range(2, 2+c), range(2+c, 2+2*c), range(2+2*c, 2+c+k)]
    rows = {e.union(pair) for a, b in combinations(parts, 2) for pair in product(a, b)}
    reverse = set(product(parts[0], parts[2]))
    check_host(HostFaces(2, 4, count(2+c+k)), 'directed', 3, 4, k, e,
               rows, reverse, c*(2*k-c))
    rows = {e.union(pair) for pair in product(range(2, 2+k), range(2+k, 2+2*k))}
    check_host(HostFaces(2, 4, count(2+2*k)), 'graph', 3, 4, k, e, rows, set(), k*k)


if __name__ == '__main__':
    exhaustive()
    for k, expected in enumerate([4, 5, 11, 14, 15, 25, 28, 33, 35], start=2):
        recover_packing(2, 2, k, expected)
    for threshold in (3, 5):
        adjacent(threshold)
