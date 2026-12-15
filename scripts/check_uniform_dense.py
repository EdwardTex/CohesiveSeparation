"""Verify both snapshots of the dense multipartite family by symmetry.

Count links exactly on edge orbits, using a product over parts for I.
Also cross-check against direct incidence peeling on small hosts.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import prod

from check_caps import labels
from check_uniform import local_delta, simplices, triangles


def family(r, b, j):
    # Vertex (i,0) in each small part is the one used in the edit.
    sizes = [1]*j + [2]*(r-j) + [3]*b
    rows = [[(i, x) for x in range(s)] for i, s in enumerate(sizes)]
    key = frozenset(row[0] for row in rows[:r])
    return rows, key


@lru_cache(None)
def local(s, mark, special):
    # Two companion edges g,h pick at most one vertex from this part.
    out = defaultdict(int)
    for x, y in product(range(-1, s), repeat=2):
        if mark == x == y and x >= 0:
            continue
        hit = (x == mark and x >= 0) + 2*(y == mark and y >= 0) + 4*(x == y and x >= 0)
        out[x >= 0, y >= 0, hit, special and x == 0, special and y == 0,
            special and x >= 0, special and y >= 0] += 1
    return out


def links(r, rows, f):
    # a,b count edge sizes, mask records the three pair intersections.
    # c,d count key vertices and u,v count vertices in small parts.
    table = {(0, 0, 0, 0, 0, 0, 0): 1}
    marks = dict(f)
    for i, row in enumerate(rows):
        nxt = defaultdict(int)
        choices = local(len(row), marks.get(i, -2), i < r)
        for (a, b, mask, c, d, u, v), n in table.items():
            for (x, y, h, p, q, l, m), t in choices.items():
                if a+x <= r and b+y <= r:
                    nxt[a+x, b+y, mask | h, c+p, d+q, u+l, v+m] += n*t
        table = nxt
    total = old = at_least = 0
    weight = sum(i < r for i, _ in f)
    for (a, b, mask, c, d, u, v), n in table.items():
        if a == b == r and mask == 7:
            total += n
            if c < r and d < r:
                old += n
            if min(u, v) >= weight:
                at_least += n
    assert not (total % 2 or old % 2 or at_least % 2)
    return total//2, old//2, at_least//2


def reps(r, b, j):
    # Number of singleton, selected double, other double, and large points.
    for s in range(j+1):
        for a in range(r-j+1):
            for t in range(r-j-a+1):
                end = r+r-s-a-t
                if end <= r+b:
                    yield frozenset([(i, 0) for i in range(s)] +
                                    [(j+i, 0) for i in range(a)] +
                                    [(j+a+i, 1) for i in range(t)] +
                                    [(i, 0) for i in range(r, end)])


def check(r, b, j, direct=False):
    rows, key = family(r, b, j)
    f0 = frozenset((i, 0) for i in range(r, 2*r))
    floor = links(r, rows, f0)[0]
    data = {f: links(r, rows, f) for f in reps(r, b, j)}
    assert all(old >= floor and rest <= floor for post, old, rest in data.values())
    assert data[f0] == (floor, floor, floor)
    if direct:
        H = {frozenset(t) for group in combinations(rows, r) for t in product(*group)}
        assert local_delta(H, key) == (3**b, j*3**b)
        c = sum(prod(map(len, g)) for g in combinations(rows[:-1], r-1))
        for idx, edges in enumerate([H, H-{key}]):
            counts = defaultdict(int)
            def stream():
                for motif in triangles(edges):
                    for e in motif:
                        counts[e] += 1
                    yield motif
            assert set(labels(edges, stream()).values()) == {floor}
            assert all(counts[f] == data[f][idx] for f in data if f in edges)
            assert set(labels(edges, simplices(edges)).values()) == {sum(map(len, rows))-3*r}
            assert set(labels(set().union(*H), edges).values()) == {c}
    print(r, b, j, len(data), floor, flush=True)


if __name__ == '__main__':
    for r, b in [(3, 4), (3, 8), (4, 8), (5, 10)]:
        for j in range(r+1):
            check(r, b, j, b == 4)
    print('PASS.')
