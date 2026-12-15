"""Enumerate width-three links and check two physical promotion switches."""
from collections import Counter
from itertools import combinations, count, product
from math import prod

from check_face_anchor import faces, maximal
from check_face_branch import subsets
from check_face_shadow import HostFaces
from check_face_thresholds import check_host
from check_face_width import check_promotion, powerset


def rate(w, n):
    a, b = divmod(n, w-1)
    return w**a * (1+b)


def inspect(rows):
    m = len(next(iter(rows)))
    assert all(len(row) == m for row in rows)
    points = frozenset.union(*rows)
    for d in range(m):
        freq = Counter(x for row in rows for x in subsets(row, d))
        k = min(freq.values())
        if k < 2:
            continue
        t, odd = divmod(d, 2)
        assert 2*len(rows) >= (2+odd)*k*3**t
        j = (m-d+1)//2
        if odd and 3*k > 2*3**j:
            level = min(3, max(0, t-j))
            assert 6*len(rows) >= (9+level)*k*3**t

    if any(not any(p <= row for row in rows) for p in subsets(points, 2)):
        return 'pair'
    conflicts = [z for z in subsets(points, 3) if not any(z <= row for row in rows)]
    for z in conflicts:
        for row in rows:
            if len(z & row) < 2:
                for x, y in combinations(z-row, 2):
                    pins = set()
                    for v in (x, y):
                        pins.update(next(p for p in subsets(row, 2)
                                         if not any(p | {v} <= t for t in rows)))
                    assert len(pins) <= 4
                    assert all(x not in t and y not in t for t in rows if pins <= t)
                return 'loose'

    # Collapse equal incidence columns and test all intersections.
    cols = {v: frozenset(row for row in rows if v in row) for v in points}
    edges = {frozenset(cols[v] for v in z) for z in conflicts}
    fork = False
    for left, right in combinations(edges, 2):
        assert len(left & right) <= 1
        if left & right:
            fork = True
            a, = left & right
            b, c = left - right
            u, v = right - left
            assert all(a & i & j for i in (b, c) for j in (u, v))
            assert b & c <= u & v
    if not fork:
        assert len(rows) <= 3**(m//2)
    return 'fork' if fork else 'disjoint'


def exhaustive():
    # Every hereditary family on five used or available points with
    # singleton faces and obstruction width at most three.
    pts = frozenset(range(5))
    all_sets = powerset(pts)
    tally = Counter()
    links = 0
    for pairs in powerset(list(subsets(pts, 2))):
        triangles = [x for x in subsets(pts, 3) if set(subsets(x, 2)) <= pairs]
        for triples in powerset(triangles):
            family = {x for x in all_sets if set(subsets(x, 2)) <= pairs
                      and set(subsets(x, 3)) <= triples}
            m = max(map(len, family))
            tops = [x for x in family if len(x) == m]
            links += 1
            for rows in powerset(tops):
                if len(rows) >= 2:
                    tally[inspect(rows)] += 1
    return links, tally


def blocks(w, m):
    sizes = [w]*(m//(w-1))
    if m % (w-1):
        sizes.append(1+m % (w-1))
    ids = count()
    return [frozenset(next(ids) for _ in range(s)) for s in sizes]


def choices(groups):
    return {frozenset.union(*groups) - set(omit) for omit in product(*groups)}


def examples():
    # A duplicated center balances the two different sizes of the petals.
    fork = {frozenset([0, 1, x, y]) for x in (2, 3) for y in (4, 5)}
    fork.add(frozenset([2, 3, 4, 5]))
    assert inspect(fork) == 'fork'
    cube = choices(blocks(3, 6))
    sparse = {row for row in cube if not {0, 3, 6} <= row}
    assert inspect(sparse) == 'loose'
    assert inspect(cube) == 'disjoint'

    # Compare every possible distribution of unpinned positions, including
    # the first enhanced odd-depth examples at gaps four and six.
    total = 0
    for w in range(2, 8):
        for m in range(1, 20):
            groups = blocks(w, m)
            worst = [rate(w, m)+1]*(m+1)
            for free in product(*(range(len(g)) for g in groups)):
                n = sum(free)
                worst[n] = min(worst[n], prod(i+1 for i in free))
            assert worst == [rate(w, n) for n in range(m+1)]
            total += m+1
    return total


def comparison():
    # Reconstruct the links for the homepage example directly from arcs.
    # Orient the ordinary graph by a total order to list its cliques.
    for w, target in ((2, 256), (3, 81)):
        groups = blocks(w, 8)
        points = frozenset.union(*groups)
        arcs = {(x, y) for i, g in enumerate(groups) for h in groups[i+1:]
                for x in g for y in h}
        for group in groups:
            if len(group) == 3:
                a, b, c = sorted(group)
                arcs.update([(a, b), (b, c), (c, a)])
        rows = maximal(faces(points, arcs))
        assert rows == choices(groups) and len(rows) == target
        freq = Counter(x for row in rows for x in subsets(row, 5))
        assert min(freq.values()) >= 6
        print(f'PASS. Width {w}, r=7, s=10, {len(rows)} local maximal faces, '
              f'minimum extension count {min(freq.values())}.')


def edits():
    # Gap three, support six. Two directed cycles, or a cycle and a missing pair.
    groups = blocks(3, 4)
    control = frozenset([6, 7])
    host = HostFaces(2, 6, count(8))
    rows = {control | row for row in choices(groups)}
    check_host(host, 'directed', 3, 6, 6, control, rows, {(0, 2), (3, 5)}, 9)
    check_promotion(3, 3, 6, 6, 3, 6, choices(blocks(3, 3)))


if __name__ == '__main__':
    links, tally = exhaustive()
    print(f'PASS. {links} links, {sum(tally.values())} active subfamilies, {dict(tally)}.')
    print(f'PASS. Fork and sparse product, {examples()} block capacity checks.')
    comparison()
    edits()
