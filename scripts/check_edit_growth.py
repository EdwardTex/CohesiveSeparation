"""Check the private-edge packing, local table bound and grouped updates."""
from itertools import combinations, product
from random import Random

from check_delta import subsets
from rank_cap import joint_cap, local_capacity, matching_overflow


def pack(edges, cover):
    roots = set(cover)
    outside = set().union(*edges) - roots
    result = []
    while roots:
        rows = {x: [e for e in edges if x in e and e - {x} <= outside] for x in roots}
        x = min(roots, key=lambda z: (len(rows[z]), z))
        assert rows[x]
        e = rows[x][0]
        result.append(e)
        near = set().union(*(f for f in edges if f & e))
        outside.difference_update(*rows[x])
        roots = {z for z in roots - near if any(f - {z} <= outside for f in rows[z])}
    assert all(not e & f for e, f in combinations(result, 2))
    inside = set().union(*result)
    assert {e for e in edges if e <= inside} == set(result)
    r = max(map(len, edges), default=0)
    d = max((sum(v in e for e in edges) for v in set().union(*edges)), default=0)
    assert len(cover) <= len(result) * r * (r+1) * d
    return result


def check_edges(V, edges):
    count = 0
    for c in subsets(V):
        if all(e & c for e in edges) and all(any(e & c == {v} for e in edges) for v in c):
            pack(edges, c)
            count += 1
    return count


def grouped(r, groups, tests):
    """Return the two explicit simple uniform hypergraphs, with no attachments."""
    w = r-1
    n = len(groups)
    g = max(groups)+1
    petals = [frozenset(range(i*w, i*w+w)) for i in range(n)]
    centres = list(range(n*w, n*w+g))
    X = frozenset(range(n*w+g))
    constraints = list(tests)
    if w > 2:
        constraints.extend({(i, 0), (i, 1)} for i in range(n))
    bans = set()
    v = len(X)
    for mask in range(1, 1 << g):
        bans.update(frozenset((v, x)) for j, x in enumerate(centres) if mask >> j & 1)
        bans.update(p | {v} for p, j in zip(petals, groups) if not (mask >> j & 1))
        v += 1
    for c in constraints:
        bans.update(p | {v} for p in petals)
        bans.update((petals[i]-{w*i+b}) | {v} for i, b in c)
        v += 1
    V = frozenset(range(v))
    new = {e for e in map(frozenset, combinations(V, r)) if not any(f <= e for f in bans)}
    edits = {p | {centres[j]} for p, j in zip(petals, groups)}
    assert edits <= new and max(sum(z in e for e in edits) for z in V) == max(
        groups.count(j) for j in range(g))
    return V, X, new - edits, new


def check_batch(r, groups, tests):
    V, X, old, new = grouped(r, groups, tests)
    n = len(groups)
    expected = {('-', X - {i*(r-1)+v for i, v in enumerate(a)})
                for a in product(range(2), repeat=n)
                if all(any(a[i] == v for i, v in clause) for clause in tests)}
    assert all(len(t) > r for _, t in expected)
    expected.add(('+', X))
    assert joint_cap(V, r, old, new, len(expected)) == expected
    assert joint_cap(V, r, old, new, len(expected)-1) is None
    # Independent powerset check on the full explicit vertex domain.
    def facets(H):
        def ok(t):
            return all(frozenset(e) in H for e in combinations(t, r))
        return {t for t in subsets(V) if ok(t) and all(not ok(t | {v}) for v in V-t)}
    a, b = facets(old), facets(new)
    assert b-a == {X} and a-b == {t for sign, t in expected if sign == '-'}
    prod = 1
    for j in set(groups):
        prod *= 1 + (r-1)**groups.count(j)
    assert check_edges(X, new-old) == prod <= local_capacity(len(V), r, new-old, len(expected))


def check_capacity():
    # Exercise a nontrivial cut without constructing the exponential local list.
    r, m = 3, 1024
    n = r*m
    edges = [frozenset(range(i, i+r)) for i in range(0, n, r)]
    stop = next(j for j in range(1, m+1) if matching_overflow(n, r, j, 1))
    h = (stop-1)*r*(r+1)
    assert h < m and local_capacity(n, r, edges, 1) == r**h
    assert local_capacity(n, r, edges, r**m + 1) == r**m
    assert local_capacity(n, r, [], 0) == 1
    return m, h


if __name__ == '__main__':
    print('Local capacity exponents before and after:', check_capacity())
    V = list(range(5))
    total = sum(check_edges(V, E) for r in (2, 3)
                for E in subsets(list(map(frozenset, combinations(V, r)))))
    rng = Random(779)
    for _ in range(100):
        V = list(range(9))
        edges = {frozenset(rng.sample(V, rng.randint(2, 5))) for _ in range(16)}
        total += check_edges(V, {e for e in edges if not any(f < e for f in edges)})
    cases = 0
    for r, groups in [(3, [0, 0, 1]), (3, [0, 1, 0, 1]), (4, [0, 1])]:
        for tests in ([], [set()], [{(0, 0), (1, 1)}], [{(0, 0)}, {(0, 1)}]):
            check_batch(r, groups, tests)
            cases += 1
    print(f'PASS. {total} minimal transversals and {cases} explicit grouped batches.')
