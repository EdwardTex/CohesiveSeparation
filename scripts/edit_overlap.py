"""Joint changes of maximal faces on two explicit r-uniform snapshots.

The direct stage uses the fixed-rank recursion. Local tables grow one
vertex at a time and report global completions on every prefix. Only
the proof uses the overlap bound. No numeric exponent is a parameter.
"""
from itertools import combinations

from enumerate_delta import greedy, maximal
from fiber_rank import enumerate_rank


def rows(vertices, r):
    return set(map(frozenset, combinations(sorted(vertices), r)))


def local_tables(domain, obstacles):
    """Successive induced maximal-independent-set tables, including the empty prefix."""
    table = {frozenset()}
    A = frozenset()
    yield A, table
    for x in sorted(domain):
        A = A | {x}
        H = [e for e in obstacles if e <= A]
        neighbors = set().union(*(e for e in H if x in e)) - {x}

        def safe(y):
            return not any(e <= y for e in H)

        nxt = set()
        for old in table:
            if not safe(old | {x}):
                nxt.add(old)
            choices = sorted(old & neighbors)
            for k in range(len(choices)+1):
                for deleted in combinations(choices, k):
                    candidate = (old - set(deleted)) | {x}
                    if maximal(safe, A, candidate):
                        nxt.add(candidate)
        table = nxt
        yield A, table


def joint(vertices, r, old, new):
    """Yield ('-', loss) or ('+', birth) once each, in unspecified order.

    A record is a frozenset of r sortable vertex names. Correct also at
    unbounded edit degree, where the prefix bound need not hold.
    """
    if r < 3:
        raise ValueError("expected uniform rank at least three")
    V = frozenset(vertices)
    all_rows = rows(V, r)
    if not (old | new) <= all_rows:
        raise ValueError("each record must be an r-set of domain vertices")
    yield from joint_bans(V, r, (all_rows-old, all_rows-new))


def joint_bans(V, r, missing):
    """Shared search on two antichains of forbidden sets, each of rank at most r."""
    order = sorted(V)
    seen = set()
    direct = []
    for i in (0, 1):
        for e in missing[1-i] - missing[i]:
            for T in enumerate_rank(V, missing[i], r, e):
                item = ('-+'[i], T)
                if item not in seen:
                    seen.add(item)
                    direct.append((i, T))
                    yield item

    for i, T in direct:
        bans = [e for e in missing[1-i] if e <= T]

        def p(s):
            return not any(e <= s for e in missing[1-i])

        def q(s):
            return not any(e <= s for e in missing[i])

        for _, table in local_tables(T, bans):
            for x in table:
                u = greedy(p, order, x)
                item = ('+-'[i], u)
                if item not in seen and not maximal(q, V, u):
                    seen.add(item)
                    yield item
