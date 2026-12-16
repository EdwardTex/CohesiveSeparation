"""Exhaust the eight-point trace lemma in docs/FIVE.md.

All points outside X are represented by actual fresh indices. For an
intersection outside X, sharing a single fresh point suffices since one
of the three records lies wholly in X. No network size bound is used.
"""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement as pairs

X = frozenset(range(8))
B = frozenset(range(6))
E = B-{5}
T = E-{0}
A = [B-{i} | {6 if i else 7} for i in range(5)]
F = [B-{0, i} | {6} for i in range(5)]  # index 0 unused


def triangles(e, f, g):
    return bool(e & f and e & g and f & g and not e & f & g)


@lru_cache(None)
def facets(s):
    assert len(s) == 6
    return tuple(s-{i} for i in s)


@lru_cache(None)
def pays(e, s, t):
    return any(triangles(e, f, g) for f in facets(s) for g in facets(t))


def inside(e, blocks):
    return any(pays(e, s, t) for s, t in pairs(blocks, 2))


def extend(q, start, size=6):
    return q | frozenset(range(start, start+size-len(q)))


def realizations(p, q, size=6):
    # First entry can be a record (size 5) in the transfer check.
    yield extend(p, 10, size), extend(q, 20)
    if len(p) < size and len(q) < 6:
        yield extend(p, 10, size), (extend(q, 20)-{20}) | {10}


def traces(size):
    return [frozenset(c) for k in range(size+1) for c in combinations(X, k)]


def state(n, *, simultaneous=False):
    pool = [A[0], *A[n+1:]]
    lost = [(F[i], [A[0], *A[i:]]) for i in range(1, n+1)]
    # A removed facet had no support even with all external live blocks.
    def allowed(q):
        s = extend(q, 10)
        # During withdrawal all other new simplices remain admissible.
        eligible = q != B if simultaneous else not E <= q and not (T | {6}) <= q
        return (eligible and
                all(not pays(e, s, s) and not any(pays(e, s, r) for r in prior)
                    for e, prior in lost))

    qs = [q for q in traces(6) if allowed(q)]
    # At round two retain the two actual partners of B-0 in addition to
    # the pool. Every possibility is tested, including repeated simplices.
    cases = []
    if n == 2:
        for p, q in pairs([B, *qs], 2):
            for s, t in realizations(p, q):
                if not pays(B-{0}, s, t):
                    continue
                if B not in (s, t) and any(pays(e, s, t) for e, _ in lost):
                    continue
                cases.append([r for r in (s, t) if r != B])
        assert cases
    # Every five-set in X in this list has support under every case.
    forced = {e for e in traces(5) if inside(e, pool) or (
        len(e) == 5 and cases and all(inside(e, pool+extra) for extra in cases))}
    checks = 0
    for e in traces(5):
        # The actual record can have private points outside X. The pool
        # lies in X and extra case payments are used only when |e|=5.
        if e in forced:
            continue
        assert not pays(e, B, B)
        for q in qs:
            for f, s in realizations(e, q, size=5):
                checks += 1
                if pays(f, B, s):
                    assert any(pays(f, r, s) for r in pool), (n, f, s)

    unpaid = {e for s in pool for e in facets(s) if e not in forced and not e <= B}
    assert unpaid == set(F[n+1:])
    # A possible third loss forces a two-point contact with B.
    escape = 0
    if cases:
        for extra in cases:
            if any(not inside(e, pool+extra) for e in unpaid):
                assert any(len(s & B) == 2 for s in extra)
                escape += 1
    return len(qs), checks, len(cases), escape


def verify():
    stats = [state(i) for i in range(3)]
    assert stats == [(240, 6753, 0, 0), (61, 1643, 0, 0), (33, 1104, 105, 34)]
    print("Trace counts, transfer tests, partner cases, escapes:", stats)
    return stats


if __name__ == "__main__":
    verify()
