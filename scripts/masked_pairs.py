"""Mixed-size forbidden sets. Pair edits may expose larger constraints."""
from edit_overlap import joint_bans


def minimal(V, r, rows):
    H = set(map(frozenset, rows))
    if r < 3 or any(not (2 <= len(e) <= r and e <= V) for e in H):
        raise ValueError("expected forbidden sets of sizes 2 through r, with r >= 3")
    return {e for e in H if not any(f < e for f in H)}


def visible(P, Q):
    return {e for e in P if not any(f <= e for f in Q)}


def masks(V, P, Q):
    """Per exterior vertex, record distinct visible obstructions, not incidences."""
    D = visible(P, Q)
    B = {v: set() for v in V}
    for f in Q:
        for e in D:
            if e < f:
                for z in f-e:
                    B[z].add(e)
    return B


def parameters(V, r, old, new):
    H = [minimal(V, r, rows) for rows in (old, new)]
    D = visible(*H) | visible(*H[::-1])
    degree = max((sum(v in e for e in D) for v in V), default=0)
    b = max((len(q) for i in (0, 1) for q in masks(V, H[i], H[1-i]).values()),
            default=0)
    return degree, b


def joint(V, r, old, new):
    V = frozenset(V)
    yield from joint_bans(V, r, [minimal(V, r, rows) for rows in (old, new)])


def encode(n, clauses):
    """Signed literals ±1,...,±n. The update deletes n disjoint forbidden pairs."""
    if n < 2:
        raise ValueError("need at least two matching edges")
    X = frozenset(range(2*n))
    V = X | frozenset(range(2*n, 2*n+len(clauses)))
    pairs = {frozenset((2*i, 2*i+1)) for i in range(n)}
    permanent = set()
    for z, clause in enumerate(clauses, 2*n):
        permanent.update(e | {z} for e in pairs)
        for x in clause:
            if not 1 <= abs(x) <= n:
                raise ValueError("invalid literal")
            v = 2*(abs(x)-1)+int(x > 0)
            permanent.update(frozenset((z, v, w)) for w in X if w//2 != v//2)
    return V, permanent | pairs, permanent, X


def frozen(n, clauses):
    """The graph layer is independent of literal signs and occurrences."""
    from itertools import combinations
    V, old, triples, X = encode(n, clauses)
    edits = sorted(tuple(sorted(e)) for e in old-triples)
    edges = set(combinations(sorted(V), 2)) - set(edits)
    width = len(V)
    start = width
    for x, y in sorted(edges):
        edges.update(combinations([x, y, *range(start, start+width)], 2))
        start += width
    return frozenset(range(start)), edges, edits, triples, X
