"""Physical checks of simultaneous vertex, simplex and intersection labels.

Use the all-on peel to tighten the padding parameters on these finite tests.
The worst-case reduction uses explicit polynomial upper bounds instead.
"""
from itertools import combinations, count
from math import comb

from check_caps import labels
from check_uniform import local_delta, simplices, triangles
from uniform_hosts import blanket, complete


def seal_simplex(H, E):
    r = len(E)
    U = set().union(*H)
    k = max(1, max(labels(H, simplices(H)).values()))
    fresh = count(max(U)+1)
    out = H.copy()
    for f in H-{E}:
        out.update(complete([*f, *[next(fresh) for _ in range(k)]], r))
    return out, k


def seal_intersection(H):
    r = len(next(iter(H)))
    deg = labels(H, triangles(H))
    def degree(a, b):
        return sum(a in f and b in f for f in H)
    feet = {e: min(combinations(sorted(e), 2), key=lambda p: degree(*p)) for e in H}
    k = max(max(deg.values()), max(degree(*p) for p in feet.values()))
    fresh = count(max(map(max, H))+1)
    out = H.copy()
    for x, y in feet.values():
        for _ in range(k):
            tip = next(fresh)
            for foot in (x, y):
                z = next(fresh)
                out.add(frozenset([foot, tip, z, *[next(fresh) for _ in range(r-3)]]))
                inner = [tip, z]+[next(fresh) for _ in range(k)]
                for a, b in combinations(inner, 2):
                    if (a, b) != (tip, z):
                        out.add(frozenset([a, b, *[next(fresh) for _ in range(r-2)]]))
    return out, k


def check(H, E, delta=None):
    expected = local_delta(H, E) if delta is None else delta
    r = len(E)
    B, s = seal_simplex(H, E)
    C, t = seal_intersection(B)
    # All new triangles charged to a pair of arms must have the
    # same effect on the old labels in the two endpoint snapshots.
    core = max(labels(set().union(*C), C).values())
    m = r+1
    while comb(m-1, r-1) < core:
        m += 1
    full = blanket(C, r, m)
    assert local_delta(full, E) == expected
    # The blanket meets each older block at just one point.
    assert set(map(frozenset, triangles(B))) == {
        frozenset(f) for f in triangles(C) if f <= B}
    all_s = list(simplices(full))
    all_t = list(triangles(full))
    for A in (full, full-{E}):
        V = set().union(*full)
        assert set(labels(V, A).values()) == {comb(m-1, r-1)}
        simplex = labels(A, (f for f in all_s if f <= A))
        ht = labels(A, (f for f in all_t if f <= A))
        assert all(simplex[e] == s for e in B-{E})
        assert all(simplex[e] == 0 for e in C-B)
        assert all(ht[e] == t for e in C & A)
        if A == full:
            before_s, before_t = simplex, ht
        else:
            assert all(simplex[e] == before_s[e] and ht[e] == before_t[e] for e in A)
    print('PASS.', len(H), 'to', len(full), 'edges, levels', comb(m-1, r-1), s, t,
          'delta', expected, flush=True)


if __name__ == '__main__':
    E = frozenset(range(3))
    # A replacement for each endpoint prevents any loss.
    check({E} | {(E-{x}) | {x+3} for x in E}, E)
    # Rank-sized lost facets can be blocked. Check that boundary too.
    check(complete(range(4), 3), E, (1, 0))
    # Larger faces survive simplex padding. The other two layers meet
    # each base edge only in single points, so test the first layer here.
    big = complete(range(5), 3)
    assert local_delta(seal_simplex(big, E)[0], E) == local_delta(big, E) == (1, 3)
