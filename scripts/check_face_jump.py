"""Check the width jump using row omissions, edge covers and physical records."""
from itertools import combinations, count, product

from check_face_branch import subsets
from check_face_cube import peel
from check_face_shadow import HostFaces
from check_face_thresholds import check_host, ordered_faces
from check_face_width import check_promotion, encode, powerset, recover, width


def cycle(n):
    return [{i, (i+1) % n} for i in range(n)]


def rows(blocks):
    # Each column lists the rows that omit it. Component indices are local.
    columns = []
    offset = 0
    for block in blocks:
        columns.extend({offset+i for i in col} for col in block)
        offset += len(set.union(*block))
    result = {frozenset(x for x, col in enumerate(columns) if i not in col)
              for i in range(offset)}
    assert len(result) == offset
    return result


def verify(facets, w, length, extra, physical=False):
    points = frozenset.union(*facets)
    assert {len(row) for row in facets} == {length}
    family = {x for row in facets for x in powerset(row)}
    assert width(points, family) == w
    if physical:
        anchor = frozenset(range(20, 20+w))
        assert recover(encode(anchor, points, family), anchor, points) == family
    ordered = [tuple(sorted(row)) for row in facets]
    for d in range(1, length):
        k = len(facets)-2*d-extra
        if k >= 3:
            assert all(sum(x <= row for row in facets) >= k for x in subsets(points, d))
            assert peel(ordered, d, k) == ordered


def boundary(n):
    # Enumerate all simple graphs of minimum degree two. A minimal edge
    # cover has a private endpoint on each selected edge.
    edges = [2**x + 2**y for x, y in combinations(range(n), 2)]
    full = 2**n-1
    bad = []
    for size in range(n//2+1, n):
        for choice in combinations(range(len(edges)), size):
            union = twice = 0
            for i in choice:
                twice |= union & edges[i]
                union |= edges[i]
            if union == full and all(edges[i] & ~twice for i in choice):
                bad.append(sum(2**i for i in choice))
    stars = [sum(2**i for i, e in enumerate(edges) if e & 2**v) for v in range(n)]
    good = 0
    for mask in range(2**len(edges)):
        if any((mask & s).bit_count() < 2 for s in stars):
            continue
        if not any(mask & b == b for b in bad):
            good += 1
    return good


def short_gaps():
    # The active rows would have to live on a complete five-vertex
    # tournament if seven births sufficed at gap two.
    pairs = list(combinations(range(5), 2))
    for mask in range(1 << len(pairs)):
        arcs = {e[::-1] if mask >> i & 1 else e for i, e in enumerate(pairs)}
        faces = ordered_faces(arcs)
        if max(map(len, faces)) <= 3:
            triples = [x for x in faces if len(x) == 3]
            assert min(sum(v in x for x in triples) for v in range(5)) < 4
    print('PASS. All 1,024 tournaments on five points exclude the seven-row gap-two case.')
    triples = set(subsets(range(5), 3)) - {frozenset(t) for t in [(0, 1, 2), (0, 3, 4), (1, 3, 4)]}
    check_promotion(3, 4, 6, 4, 3, 7, triples)
    check_promotion(3, 4, 5, 4, 3, 10, set(subsets(range(5), 2)))
    e = frozenset([0, 1])
    parts = [[2, 3], [4, 5], [6, 7]]
    rows = {e.union(items) for items in product(*parts)}
    check_host(HostFaces(2, 5, count(8)), 'acyclic', 3, 5, 4, e, rows, set(), 8)
    rows = {e.union([x, y]) for a, b in combinations(parts, 2) for x, y in product(a, b)}
    reverse = set(product(parts[0], parts[2]))
    check_host(HostFaces(2, 4, count(8)), 'directed', 3, 4, 4, e, rows, reverse, 12)
    rows = {e.union([x, y]) for x, y in product(range(2, 6), range(6, 10))}
    check_host(HostFaces(2, 4, count(10)), 'graph', 3, 4, 4, e, rows, set(), 16)


def pair_edits():
    # All cells use r=3, s=6 and k=4. Reconstruct the directed facets from
    # arcs, including the private vertices added when protecting old faces.
    e = frozenset([0, 1])
    directed = [{1, 2}, {3, 5, 6}, {1, 3, 5, 6}, {0, 4, 6}, {0, 1, 2}, {0, 3, 4}, {0, 4, 5}]
    assert all((x in directed[y]) != (y in directed[x]) for x, y in combinations(range(7), 2))
    reverse = {(y+2, x+2) for x, out in enumerate(directed) for y in out if x > y}
    facets = [(1, 2, 5, 6), (1, 2, 3, 6), (1, 2, 3, 5), (0, 4, 5, 6),
              (0, 1, 2, 4), (0, 3, 4, 6), (0, 3, 4, 5)]
    rows = {e.union(x+2 for x in row) for row in facets}
    check_host(HostFaces(2, 6, count(9)), 'directed', 3, 6, 4, e, rows, reverse, 7)
    rows = {e.union([x, y, z, 8]) for x, y, z in product([2, 3], [4, 5], [6, 7])}
    check_host(HostFaces(2, 6, count(9)), 'graph', 3, 6, 4, e, rows, set(), 8)
    check_host(HostFaces(2, 6, count(6)), 'simultaneous', 3, 6, 4, frozenset(range(4)),
               {frozenset(range(6))}, set(), 1)


if __name__ == '__main__':
    assert boundary(4) == 3 and boundary(6) == 0
    print('PASS. Among labelled graphs of minimum degree two, width n/2 '
          'allows the three squares on four vertices and no graph on six.')
    for n in range(4, 14):
        blocks = [cycle(4+n % 4)] + [cycle(4)]*(n//4-1)
        verify(rows(blocks), (n+1)//2 + (n % 4 == 2), n-2, 0, n <= 8)
    plane = [{i, (i+1) % 7, (i+3) % 7} for i in range(7)]
    thick = cycle(4) + [{0, 1}, {2, 3}]
    verify(rows([plane]), 3, 4, 1, True)
    verify(rows([plane, thick]), 5, 10, 1)
    print('PASS. Cycle unions through 13 rows and Fano constructions with 7 and 11 rows.')
    check_promotion(3, 4, 7, 4, 3, 7, rows([plane]))
    pair_edits()
    short_gaps()
