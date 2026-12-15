"""Compare endpoint snapshots on the same explicit integer vertex set.

pairs:     set of sorted pairs
signed:    dict from sorted pairs to sign bits (0 positive, 1 negative)
ordered:   set of directed arcs (a digon excludes the pair)
bicliques: set of (row, column) cells, using disjoint shore identifiers
triples:   set of three-element frozensets

All public generators work with vertex sets. No edits to intermediate
snapshots and no previously materialized family are required.
"""
from itertools import combinations, product

from enumerate_delta import greedy, maximal, pairs, prefix, signed, tournament, triples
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


def grouped_joint(vertices, kind, old, new):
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


def regions(V, kind, table, x, seed, ok):
    """Cover the feasible extensions by x. Each seed blocks x on the other side."""
    if kind == 'pairs':
        yield seed, frozenset(v for v in V-{x} if key(v, x) in table)
    elif kind == 'signed':
        a = min(seed)
        yield seed, frozenset(v for v in V-{x} if ok(frozenset((a, x, v))))
    elif kind == 'ordered':
        def before(a, b):
            return (a, b) in table and (b, a) not in table

        yield seed, frozenset(v for v in V-{x} if before(x, v))
        for a in sorted(V-{x}):
            if before(a, x):
                left = {v for v in V-{x} if (v == a or before(v, a)) and before(v, x)}
                right = {v for v in V-{x} if before(a, v) and before(x, v)}
                yield seed | {a}, frozenset(left | right)
    else:
        raise ValueError(kind)


class Search:
    """One sign and one fixed interval. Guards enforce exact time maximality."""

    def __init__(self, V, kind, sign, a, b, guards=(frozenset(),), span=None):
        self.V, self.sign, self.span = V, sign, span
        self.rules = model(kind, a)
        self.ok = self.rules[0]
        self.other, self.reverse_local = model(kind, b)
        self.order = sorted(V)
        direct, indirect = {}, {}

        def add(target, required, domain):
            if required <= domain:
                for guard in guards:
                    seed = required | guard
                    if seed <= domain and self.ok(seed):
                        if span is not None and len(seed) == 1:
                            for v in sorted(domain-seed):
                                if self.ok(seed | {v}):
                                    target[seed | {v}, domain] = None
                        else:
                            target[seed, domain] = None

        for size in range(2, 3 if kind == 'pairs' else 4):
            for row in combinations(self.order, size):
                f = frozenset(row)
                p, q = self.ok(f), self.other(f)
                if p and not q and all(self.other(f-{x}) for x in f):
                    add(direct, f, V)
                if q and not p and all(self.ok(f-{x}) for x in f):
                    for x in row:
                        for seed, domain in regions(V, kind, b, x, f-{x}, self.other):
                            add(indirect, seed, domain)
        self.jobs = (list(direct), list(indirect))

    def projects(self, U, seed, domain):
        """Recover the only possible candidate for a given completion."""
        c = U & domain
        return (seed <= c and maximal(self.ok, domain, c)
                and greedy(self.ok, self.order, c) == U)

    def ticks(self, phase):
        jobs = self.jobs[phase]
        for i, (seed, domain) in enumerate(jobs):
            for c in prefix(domain, *self.rules, required=seed):
                U = greedy(self.ok, self.order, c) if phase else c
                emit = (not phase or (self.other(U) and not maximal(self.other, self.V, U)))
                if emit and not any(self.projects(U, *jobs[j]) for j in range(i)):
                    yield self.sign, U, self.span, phase
                else:
                    yield None


def compare(V, searches, local_bound=None):
    """All direct ticks precede all extension ticks, before scheduling."""
    n = len(V)
    h = n+2 if local_bound is None else local_bound
    p = sum(len(job.jobs[0])+(1+n*h)*len(job.jobs[1]) for job in searches)

    def ticks():
        for phase in (0, 1):
            for job in searches:
                yield from job.ticks(phase)

    if p:
        yield from schedule(ticks, n, p)


def joint(vertices, kind, old, new):
    """Polynomial delay and space, even when the number of edits is unbounded."""
    V = frozenset(vertices)
    searches = [Search(V, kind, sign, a, b)
                for sign, a, b in (('-', old, new), ('+', new, old))]
    for sign, S, _, _ in compare(V, searches):
        yield sign, S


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


def paired_cover(records):
    """Group triples by a common pair, using at most 3 times the optimum."""
    faces = {}
    for f in sorted(records, key=sorted):
        if not any(e <= f for e in faces):
            for pair in combinations(sorted(f), 2):
                faces[frozenset(pair)] = None
    return [(f, next(e for e in faces if e <= f)) for f in sorted(records, key=sorted)]


def triple_joint(vertices, old, new):
    """Cumulative quadratic bound with a logarithmic pair cover.

    Correct on all inputs. The number of choices per direct change may
    grow exponentially outside the cover promise. Space grows with output.
    """
    V = frozenset(vertices)
    order = sorted(V)
    for sign, a, b in (('-', old, new), ('+', new, old)):
        ok, generate = triples(a)
        other = triples(b)[0]
        active = paired_cover(a-b)
        for i, (seed, _) in enumerate(active):
            for t in generate(V, seed):
                if any(f <= t for f, _ in active[:i]):
                    continue
                yield sign, t
                visited = set()
                for choices in product(*masks(t, active)):
                    s = t - frozenset().union(*choices)
                    if s in visited:
                        continue
                    visited.add(s)
                    if maximal(other, V, s) and greedy(ok, order, s) == t:
                        yield ('+' if sign == '-' else '-'), s
