"""Recover anchored tournaments from arcs, then count surviving vertex sets."""
from itertools import combinations, permutations, product

from check_face_branch import subsets
from check_face_cube import peel
from check_face_shadow import cliques


def faces(vertices, arcs):
    # Every transitive tournament has a unique source. Extend in that order.
    def extend(prefix, rest):
        yield prefix
        for x in rest:
            yield from extend(prefix | {x}, {y for y in rest if (x,y) in arcs})
    return set(extend(frozenset(), set(vertices)))


def maximal(family):
    return family - {w-{x} for w in family for x in w}


def exhaustive():
    n = 5
    edges = list(combinations(range(n), 2))
    cases = 0
    for flags in product(range(3), repeat=len(edges)):
        arcs = {e if f == 1 else e[::-1] for e, f in zip(edges, flags) if f}
        family = faces(range(n), arcs)
        for anchor in [frozenset([0, 1]), frozenset([0, 1, 2])]:
            if anchor not in family:
                continue
            # Filter the oriented graph, independently of the face listing.
            def compatible(points):
                return any(all((x,y) in arcs for x,y in combinations(order, 2))
                           for order in permutations(sorted(points)))
            allowed = {x for x in range(n) if compatible(anchor | {x})}
            trim = {(x,y) for x,y in arcs if x in allowed and y in allowed
                    and compatible(anchor | {x,y})}
            cut = faces(allowed, trim)
            assert cut == {w for w in family if anchor | w in family}
            assert maximal(cut) == {w for w in maximal(family) if anchor <= w}
            cases += 1
    return cases


def instance(d, q, k):
    # Each block uses a cycle, a missing pair or a regular five-tournament.
    blocks = []
    if k == 2:
        blocks = [3]*((d+1)//2)+[2]*((d+1)%2)+[1]*(q-1)
    elif d == 1:
        blocks = [5]+[1]*(q-2)
    else:
        blocks = [3]*(d//2+1)+[2]*(d%2)+[1]*(q-2)
    e = frozenset([0, 1])
    n = 2
    arcs = {(0, 1)}
    for size in blocks:
        arcs.update(product(range(n), range(n, n+size)))
        if size in (3, 5):
            arcs.update((n+i, n+(i+j) % size) for i in range(size) for j in range(1, size//2+1))
        n += size
    after = faces(range(n), arcs)
    before = faces(range(n), arcs-{(0,1)})
    assert after-before == {x for x in after if e <= x}
    tops = maximal(after)
    assert all(len(x) == d+2+q and e <= x for x in tops)
    expected = 3**((d+1)//2)*2**((d+1)%2) if k == 2 else (5 if d == 1 else 3**(d//2+1)*2**(d%2))
    assert len(tops) == expected
    assert len(peel([sorted(w-e) for w in tops], d, k)) == expected
    # Re-encode the exact same external family by missing triples, including
    # pair conflicts padded to rank three with any point of the anchor.
    f = e | {-1}
    vertices = range(-1, n)
    records = {t for t in subsets(vertices, 3) if t-f in after}
    s = d+3+q
    layers = cliques(records, 3, s)
    assert not layers[s+1]
    assert {x for layer in layers.values() for x in layer if f <= x} == {
        w | {-1} for w in after-before}


if __name__ == '__main__':
    print('PASS.', exhaustive(), 'valid anchors in all 59049 oriented graphs on five vertices.')
    for q in range(1, 4):
        for d in range(6):
            instance(d, q, 2)
    for q in (2, 3):
        for d in range(7):
            instance(d, q, 3)
    print('PASS. 32 directed sites and their physical three-uniform encodings.')
