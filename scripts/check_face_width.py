"""Recover external links from physical records and compare fixed-arity edits."""
from collections import Counter
from itertools import count

from check_face_anchor import maximal
from check_face_branch import subsets
from check_face_cube import peel
from check_face_port import local
from check_face_shadow import HostFaces, cliques
from check_face_thresholds import live


def powerset(points):
    return [x for k in range(len(points)+1) for x in subsets(points, k)]


def width(points, family):
    return max((len(x) for x in powerset(points)
                if x not in family and all(x-{v} in family for v in x)), default=0)


def check_width(records, anchor, points, births, expected):
    # Test the input and output versions of the criterion independently.
    p = len(anchor)
    small = [x for x in powerset(points) if len(x) <= p]
    from_records = {x for x in small if any(t not in records
                                            for t in subsets(anchor | x, p))}
    from_list = {x for x in small if not any(anchor | x <= w for w in births)}
    assert from_records == from_list
    for w in range(1, p+1):
        valid = all(any(y <= x and len(y) <= w for y in from_records)
                    for x in from_records)
        assert valid == (w >= expected)


def encode(anchor, points, family):
    return {t for t in subsets(anchor | points, len(anchor)) if t-anchor in family}


def recover(records, anchor, points):
    return {x for x in powerset(points)
            if all(t in records for t in subsets(x | anchor, len(anchor)))}


def exhaustive():
    points = frozenset(range(4))
    candidates = powerset(points)[1:]
    links = checks = failures = 0
    for mask in range(1 << len(candidates)):
        family = {frozenset()} | {x for i, x in enumerate(candidates) if mask >> i & 1}
        if any(x-{v} not in family for x in family for v in x):
            continue
        links += 1
        w = width(points, family)
        for p in range(2, 6):
            anchor = frozenset(range(4, 4+p))
            records = encode(anchor, points, family)
            actual = recover(records, anchor, points)
            assert (family == actual) == (p >= w)
            if p < w:
                failures += 1
                continue
            m = max(map(len, family))
            layers = cliques(records, p, p+m)
            assert not layers[p+m+1]
            assert layers[p+m] == {anchor | x for x in family if len(x) == m}
            faces = set().union(*layers.values())
            births = {x for x in maximal(faces) if anchor <= x}
            assert {x-anchor for x in births} == maximal(family)
            check_width(records, anchor, points, births, w)
            for d in range(m):
                for k in (2, 3, 4):
                    expected = peel([tuple(sorted(x)) for x in family if len(x) == m], d, k)
                    found = peel([tuple(sorted(x-anchor)) for x in layers[p+m]], d, k)
                    assert set(expected) == set(found)
            checks += 1
    assert links == 167 and failures > 0
    return links, checks, failures


def promotion(w, target):
    p, r, s = 4, 5, 7
    source, tops = local(w, target)
    rows = {x-source for x in tops}
    check_promotion(p, r, s, 3, w, target, rows)


def check_promotion(p, r, s, k, w, target, rows):
    points = frozenset.union(*rows)
    family = {x for row in rows for x in powerset(row)}
    assert width(points, family) == w
    anchor = frozenset(range(20, 20+p))
    host = HostFaces(p, s, count(100))
    host.records.update(encode(anchor, points, family))
    expected = {anchor | x for x in rows}
    for x in expected:
        host.backup(anchor, x)
    support = Counter(x for row in expected for x in subsets(row, r))
    assert all(n >= k for x, n in support.items() if anchor <= x)
    old_objects = {x for x in support if not anchor <= x}
    port = min(old_objects, key=lambda x: (support[x], sorted(x)))
    assert 1 <= support[port] < k
    protect = old_objects-{port}
    for _ in range(k-support[port]):
        protect.update(set(subsets(host.extend(port), r))-{port})
    for x in protect:
        host.block(x, s, k)

    # Reconstruct each snapshot independently. Only anchor can be toggled.
    before = host.layers([anchor])
    after = host.layers([])
    assert before[p] < after[p] and after[p]-before[p] == {anchor}
    old = maximal(set().union(*before.values()))
    new = maximal(set().union(*after.values()))
    assert old <= new and new-old == expected and len(expected) == target
    # The only possible losses below rank p are anchor minus one point.
    assert all(any(x < t for t in before[p]) for x in subsets(anchor, p-1))
    # Auxiliary vertices not even compatible with the anchor add only
    # singleton obstructions. Recover all compatible points from cliques.
    assert {x-anchor for layer in after.values() for x in layer if anchor <= x} == family
    check_width(after[p], anchor, points, new-old, w)
    low = live(before[s], r, s, k)
    high = live(after[s], r, s, k)
    assert port in before[r] and port not in low and port in high and low <= high
    print(f'PASS. p={p}, r={r}, s={s}, k={k}, width={w}, {len(after[p])} records, '
          f'{target} births, no losses, designated old object promoted.')


if __name__ == '__main__':
    links, checks, failures = exhaustive()
    print(f'PASS. {links} hereditary families, {checks} exact recodings and '
          f'{failures} failures below the minimum arity.')
    for w, target in ((2, 7), (3, 5), (4, 4)):
        promotion(w, target)
