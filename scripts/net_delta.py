"""Compare endpoint snapshots on the same explicit integer vertex set.

pairs:     set of sorted pairs
signed:    dict from sorted pairs to sign bits (0 positive, 1 negative)
ordered:   set of directed arcs (a digon excludes the pair)
bicliques: set of (row, column) cells, using disjoint shore identifiers

All public generators work with vertex sets. No edits to intermediate
snapshots and no previously materialized family are required.
"""
from itertools import combinations

from enumerate_delta import greedy, maximal, pairs, prefix, signed, tournament
from schedule import schedule


def key(x, y):
    return (x, y) if x < y else (y, x)


def model(kind, table):
    if kind == "pairs":
        return pairs(lambda a, b: key(a, b) in table)
    if kind == "signed":
        return signed(lambda a, b: table.get(key(a, b)))
    if kind == "ordered":
        return tournament(lambda a, b: (a, b) in table)
    raise ValueError(kind)


def anchors(V, ok, other, edited):
    """All minimal other-side obstructions feasible on this side.

    Group each forbidden triple under one edited pair it contains.
    """
    for e in edited:
        if ok(e) and not other(e):
            yield e, e
    for row in combinations(sorted(V), 3):
        t = frozenset(row)
        if not ok(t) or other(t):
            continue
        if all(other(t-{x}) for x in t):
            yield t, next(e for e in edited if e <= t)


def masks(T, active):
    """List ways to avoid each group within T."""
    groups = {}
    for f, e in active:
        if f <= T:
            groups.setdefault(e, set()).update(f-e)
    for e, thirds in groups.items():
        choices = [{x} for x in sorted(e)]
        if thirds:
            choices.append(thirds)
        yield choices


def streams(V, rules, active):
    """Merge mandatory enumerations, giving the first obstruction priority."""
    def ticks():
        for i, (e, _) in enumerate(active):
            for T in prefix(V, *rules, required=e):
                yield None if any(f <= T for f, _ in active[:i]) else T

    if active:
        yield from schedule(ticks, len(V), len(active))


def joint(vertices, kind, old, new):
    """Yield ('-', S) for losses and ('+', S) for births."""
    V = frozenset(vertices)
    order = sorted(V)
    changed = set(old) ^ set(new)
    if kind == "signed":
        changed.update(e for e in old.keys() & new.keys() if old[e] != new[e])
    edited = sorted({frozenset(e) for e in changed}, key=lambda f: sorted(f))
    for sign, a, b in (("-", old, new), ("+", new, old)):
        rules = model(kind, a)
        alt = model(kind, b)
        active = list(anchors(V, rules[0], alt[0], edited))
        for T in streams(V, rules, active):
            yield sign, T
            # Enumerating the actual local maxima avoids keeping a seen set.
            # The product of the mask sizes bounds their number.
            for S in prefix(T, *alt):
                if maximal(alt[0], V, S) and greedy(rules[0], order, S) == T:
                    yield ("+" if sign == "-" else "-"), S


def concepts(rows, x, safe):
    """Closed intersections inside rows[x], pruned by an upward condition."""
    order = sorted(rows)
    if safe(rows[x]):
        stack = [(rows[x], 0)]
    else:
        stack = []
    while stack:
        S, start = stack.pop()
        yield S | frozenset(i for i in rows if S <= rows[i])
        for k in range(start, len(order)):
            T = S & rows[order[k]]
            if T != S and safe(T) and not any(
                    T <= rows[j] and not S <= rows[j] for j in order[:k]):
                stack.append((T, k+1))


def biclique_losses(left, right, old, new):
    """One-sided changes for arbitrary mixed edits, including empty shores."""
    def neighborhood(A, B, table):
        return {a: frozenset(b for b in B if (a, b) in table) for a in A}

    def tags():
        P, Q = old, new
        for A, B, reverse in ((left, right, False), (right, left, True)):
            rows = neighborhood(A, B, P)
            if not reverse:
                for x, y in sorted(P-Q):
                    yield rows, x, lambda R, y=y: y in R
            for x, y in sorted(Q-P):
                bad = [row for i, row in rows.items() if (i, y) not in Q]
                yield rows, x, lambda R, bad=bad: all(not R <= row for row in bad)
            P, Q = ({(b, a) for a, b in H} for H in (P, Q))

    tests = list(tags())

    def ticks():
        for i, (rows, x, safe) in enumerate(tests):
            for S in concepts(rows, x, safe):
                prior = any(z in S and check(S - adj.keys())
                            for adj, z, check in tests[:i])
                yield None if prior else S

    if tests:
        yield from schedule(ticks, len(left)+len(right), len(tests))
