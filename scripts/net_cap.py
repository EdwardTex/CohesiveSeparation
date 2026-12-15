"""Sequential reference for bounded-output parallel net enumeration.

Each table contains at most 'limit' distinct entries. Overflow is a proof
that the output exceeds the supplied cap. Python sets model duplicate
elimination at one parallel gate, not a complexity claim about hashing.
"""
from functools import lru_cache
from itertools import product

from enumerate_delta import maximal
from net_delta import Search
from time_clique import time_searches


class Overflow(Exception):
    pass


def bounded(rows, limit):
    out = set()
    for row in rows:
        out.add(row)
        if len(out) > limit:
            raise Overflow
    return out


def intersections(initial, universe, count, limit, safe=lambda x: True):
    """Double the maximum number of rows whose intersection is represented."""
    curr = bounded((s for s in [universe, *initial] if safe(s)), limit)
    width = 1
    while width < count:
        curr = bounded((a & b for a, b in product(curr, repeat=2) if safe(a & b)), limit)
        width *= 2
    return curr


def cross(left, right, allowed, limit):
    rows = {x: frozenset(y for y in right if allowed(x, y)) for x in left}
    for b in intersections(rows.values(), right, len(left), limit):
        yield b | frozenset(x for x, r in rows.items() if b <= r)


def bounded_maxima(domain, mandatory, ok, limit, directed=None):
    """Maxima containing mandatory. A signed search requires a nonempty seed.

    If directed is supplied it is the directed arc set, including any digons.
    Otherwise ok on the residual domain must be determined by pairs.
    """
    if not ok(mandatory) or not mandatory <= domain:
        return set()

    def valid(s):
        return ok(s | mandatory)

    optional = frozenset(x for x in domain-mandatory if valid({x}))

    def together(x, y):
        return valid({x, y})

    def before(x, y):
        return (x, y) in directed and (y, x) not in directed

    def chain(s):
        return tuple(sorted(s, key=lambda x: sum(before(y, x) for y in s)))

    def weave(a, b):
        # All subcalls are indexed by contiguous intervals of two fixed orders.
        @lru_cache(None)
        def rect(u, v):
            if not u or not v:
                return bounded([frozenset(u+v)], limit)
            if len(u) < len(v):
                return rect(v, u)
            if len(u) == 1:
                return bounded(cross(frozenset(u), frozenset(v), together, limit), limit)

            def candidates():
                mid = len(u)//2
                yield from rect(u[mid:], v)
                for i in range(mid):
                    pivot = u[i]
                    for cut in range(len(v)+1):
                        L = rect(u[:i], v[:cut])
                        R = rect(u[mid:], v[cut:])
                        for s, t in product(L, R):
                            l = frozenset(x for x in s if before(x, pivot) and together(x, pivot))
                            r = frozenset(y for y in t if before(pivot, y) and together(pivot, y))
                            for c in cross(l, r, lambda x, y: before(x, y) and together(x, y), limit):
                                yield c | {pivot}

            return bounded((c for c in candidates()
                            if maximal(valid, frozenset(u+v), c)), limit)

        return rect(chain(a), chain(b))

    def split(order):
        if len(order) <= 1:
            return bounded([frozenset(order)], limit)
        mid, v = len(order)//2, frozenset(order)
        halves = split(order[:mid]), split(order[mid:])

        def candidates():
            for s, t in product(*halves):
                if directed is None:
                    yield from cross(s, t, together, limit)
                else:
                    yield from weave(s, t)

        return bounded((c for c in candidates() if maximal(valid, v, c)), limit)

    return {s | mandatory for s in split(sorted(optional))}


def compare_cap(V, tasks, cap, arcs=None):
    """Only compare global candidates. No greedy completions or path search."""
    n = len(V)
    for job in tasks:
        for phase in (0, 1):
            limit = cap*(1+n*(n+2)) if phase else cap
            for seed, domain in job.jobs[phase]:
                graph = arcs[job.sign] if arcs is not None else None
                for c in bounded_maxima(domain, seed, job.ok, limit, graph):
                    if not phase or (maximal(job.ok, V, c) and job.other(c)
                                     and not maximal(job.other, V, c)):
                        yield job.sign, c, job.span, phase


def joint_cap(vertices, kind, old, new, cap):
    """Return the full difference, or None if more than cap answers exist."""
    V = frozenset(vertices)
    tasks = [Search(V, kind, sign, a, b)
             for sign, a, b in (('-', old, new), ('+', new, old))]
    arcs = {'-': old, '+': new} if kind == 'ordered' else None
    try:
        return bounded(((s, c) for s, c, _, _ in compare_cap(V, tasks, cap, arcs)), cap)
    except Overflow:
        return None


def temporal_cap(n, H, w, g, old, new, cap):
    from time_clique import expand_times
    V, cuts, tasks, A, B = time_searches(n, H, w, g, old, new)
    try:
        items = compare_cap(V, tasks.values(), cap)
        return bounded(expand_times(V, cuts, A, B, w, items), cap)
    except Overflow:
        return None


def biclique_cap(left, right, old, new, cap):
    """One-sided loss cutoff. Empty shores are allowed."""
    def losses():
        P, Q = old, new
        for U, V, dual in [(left, right, False), (right, left, True)]:
            rows = {x: frozenset(y for y in V if (x, y) in P) for x in U}
            for x, y in P ^ Q:
                if dual and (x, y) in P:
                    continue
                if (x, y) in P:
                    def safe(s):
                        return y in s
                else:
                    def safe(s):
                        return all(not s <= row or (u, y) in Q for u, row in rows.items())
                table = intersections([r & rows[x] for r in rows.values()],
                                      rows[x], len(rows), cap, safe)
                for s in table:
                    yield s | frozenset(u for u, r in rows.items() if s <= r)
            P, Q = ({(y, x) for x, y in H} for H in (P, Q))

    try:
        return bounded(losses(), cap)
    except Overflow:
        return None
