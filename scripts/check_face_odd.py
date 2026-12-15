"""Reconstruct critical three-support instances from actual p-records."""
from itertools import product

from check_face_branch import subsets
from check_face_cube import peel
from check_face_shadow import cliques


def layers_of_link(p, vertices, bans, anchor):
    # Each forbidden set of size <=p rules out all p-records containing it.
    # Test all anchor-containing faces from just those missing records.
    def allowed(t):
        return all(not b <= t for b in bans)

    records = {t for t in subsets(anchor | vertices, p) if allowed(t)}
    # Independent verification after inserting the anchor.
    s = p + len(vertices)
    points = list(vertices)
    valid = {frozenset()}
    for v in sorted(points):
        add = set()
        for x in valid:
            if all(t | {v} in records for t in subsets(anchor | x, p-1)):
                add.add(x | {v})
        valid |= add
    assert anchor in records and all(allowed(t) for t in valid)
    assert all(x <= vertices for x in valid)
    if len(vertices) <= 8:
        actual = cliques(records, p, s)
        assert {x-anchor for group in actual.values() for x in group if anchor <= x} == valid
    return valid


def verify(p, d, q, n, bans, expected):
    vertices = frozenset(range(n))
    anchor = frozenset(range(n, n+p))
    assert all(1 <= len(b) <= p for b in bans)
    family = layers_of_link(p, vertices, bans, anchor)
    facets = family - {x-{v} for x in family for v in x}
    assert facets == expected
    assert all(len(x) == d+q for x in facets)
    assert len(peel([sorted(x) for x in facets], d, 3)) == len(facets)
    # An old port of support one or two must exist.
    assert min(sum(x <= w for w in facets)
               for w in facets for x in subsets(w, d+1)) in (1, 2)


def ring_cover(p, q):
    d = p-2
    n = 2*p-1
    sizes = [5 if p % 2 else 7] + [4]*((p-3)//2)
    assert sum(sizes) == n
    edges = []
    for size in sizes:
        start = len(edges)
        edges.extend({start+i, start+(i+1) % size} for i in range(size))
    banned = {z for z in subsets(range(n), p)
              if len(set.union(*(edges[i] for i in z))) == n}
    expected = {frozenset(i for i, ends in enumerate(edges) if v not in ends)
                for v in range(n)}
    assert len(expected) == n
    fixed = frozenset(range(n, n+q-p+1))
    verify(p, d, q, n+len(fixed), banned, {w | fixed for w in expected})


def product_bound(p, d, q):
    u, a = divmod(d+2, p-1)
    sizes = [p]*u + ([a+1] if a else [])
    groups = [frozenset(range(sum(sizes[:i]), sum(sizes[:i+1])))
              for i in range(len(sizes))]
    n = sum(sizes)+q-2
    expected = {frozenset(range(n))-set(holes) for holes in product(*groups)}
    assert len(expected) == p**u*(a+1)
    verify(p, d, q, n, set(groups), expected)


def components():
    """Enumerate small conflict hypergraphs and check the component argument."""
    cases = 0
    for p, n in ((3, 6), (4, 6), (5, 7)):
        vertices = frozenset(range(n))
        edges = list(subsets(vertices, p))
        # Two edges sharing p-1 columns cannot survive column identification.
        def extend(start, chosen):
            yield chosen
            for i in range(start, len(edges)):
                e = edges[i]
                if all(len(f & e) <= p-2 for f in chosen):
                    yield from extend(i+1, chosen+[e])

        for family in extend(0, []):
            if not family or any(not frozenset.intersection(*(f for f in family if e & f))
                                 for e in family):
                continue
            blocks = {frozenset(f for f in family if e & f) for e in family}
            assert sum(map(len, blocks)) == len(family)
            independent = {x for k in range(n+1) for x in subsets(vertices, k)
                           if not any(e <= x for e in family)}
            maximal = independent - {x-{v} for x in independent for v in x}
            total = 1
            for block in blocks:
                domain = frozenset.union(*block)
                modes = {x & domain for x in maximal}
                assert len(modes) >= p + (len(block) > 1)
                for i in frozenset.intersection(*block):
                    assert {w for w in modes if i not in w} == {domain-{i}}
                total *= len(modes)
            assert total == len(maximal)
            cases += 1
    return cases


def arithmetic():
    cases = 0
    for p in range(3, 81):
        for q in {2, p-1, p}:
            lb = []
            for d in range(12*p):
                if d < p-2:
                    cost = d+3
                elif d == p-2:
                    cost = 2*p-(q >= p-1)
                else:
                    cost = min((c+1)*lb[d-c] for c in range(1, p))
                lb.append(cost)
                u, a = divmod(d+2, p-1)
                formula = p**u*(a+1)
                if q >= p-1 and a == 1 and u:
                    formula -= p**(u-1)
                assert cost == formula, (p, d, q, cost, formula)
                if u >= 2 and a == 1:
                    # A smaller missing set already attains the stronger bound.
                    assert all((c+1)*lb[d-c] >= 2*p**u for c in range(1, p-1))
                cases += 1
    return cases


if __name__ == '__main__':
    for p in range(3, 7):
        ring_cover(p, p-1)
    for p in (3, 4, 5):
        for d in range(6):
            product_bound(p, d, 2)
    print('PASS. Four cycle covers, 18 products,', components(), 'conflict families and',
          arithmetic(), 'scalar recurrence checks.')
