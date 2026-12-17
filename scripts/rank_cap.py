"""Sequential simulation of capped independent-set tables for fixed rank.

The ground set has explicit, sortable vertex names. Edges are frozensets.
Static inputs list forbidden sets. Dynamic inputs list present r-records.
None means that more than the requested number of answers exist.
"""
from itertools import combinations, product

from enumerate_delta import maximal
from net_cap import Overflow, bounded, bounded_maxima


def lists(domain, bans, rank, limit, mandatory=frozenset()):
    """Enumerate the maximal independent sets containing mandatory."""
    if not mandatory <= domain:
        return set()
    root = frozenset(f-mandatory for f in bans if f <= domain)
    if frozenset() in root:
        return set()

    def solve(V, H, r):
        # H contains no empty edge. Singletons remove unusable vertices.
        V = V - {next(iter(f)) for f in H if len(f) == 1}
        H = frozenset(f for f in H if f <= V)
        if not H:
            return bounded([V], limit)

        def ok(s):
            return all(not f <= s for f in H)

        if r <= 2:
            return bounded_maxima(V, frozenset(), ok, limit)

        def merge(A, B):
            # A and B are individually independent, so every relevant
            # forbidden set uses both sides. Fixing one drops the rank.
            edges = [f for f in H if f <= A | B]

            def side(U, fixed):
                residual = frozenset(f & U for f in edges if f <= U | fixed)
                return solve(U, residual, r-1)

            table = set()

            def normalize(X):
                # Retain a pair only if both shores are maximal.
                for Y in side(B, X):
                    if maximal(lambda s: ok(s | Y), A, X):
                        table.add((X, Y))
                        if len(table) > limit:
                            raise Overflow

            for count in range(min(r-1, len(B))+1):
                for j in combinations(sorted(B), count):
                    for X in side(A, frozenset(j)):
                        normalize(X)

            width = r-1
            while width < len(B):
                projections = {x for x, _ in table}
                # The table persists, so arity one is already present.
                for size in range(2, r+1):
                    for group in combinations(projections, size):
                        normalize(frozenset.intersection(*group))
                width += width//(r-1)
            return (x | y for x, y in table)

        def tree(order):
            if len(order) < 2:
                return bounded([frozenset(order)], limit)
            mid = len(order)//2
            L, R = tree(order[:mid]), tree(order[mid:])
            domain = frozenset(order)
            return bounded((s for a, b in product(L, R) for s in merge(a, b)
                            if maximal(ok, domain, s)), limit)

        return tree(sorted(V))

    return {s | mandatory for s in solve(domain-mandatory, root, rank)}


def static_cap(vertices, bans, r, cap, mandatory=()):
    try:
        return lists(frozenset(vertices), bans, r, cap, frozenset(mandatory))
    except Overflow:
        return None


def matching_overflow(n, r, m, cap):
    """True certifies D>cap from m induced disjoint edits in a direct face."""
    if not m:
        return False
    return r**m > cap + cap**r + (n+1)**(r-1) * (r-1)**m


def packing_bound(edges, r):
    """Divide by an upper bound on a closed distance-two ball."""
    if not edges:
        return 0
    degree = {}
    for f in edges:
        for v in f:
            degree[v] = degree.get(v, 0)+1
    width = r*(max(degree.values())-1)
    ball = 1+width*width
    return (len(edges)+ball-1)//ball


def local_capacity(n, r, edges, cap):
    """Bound the local list if the joint difference has at most cap items.

    A larger list certifies overflow even if it contains common extensions.
    Keep the older bound by the number of edited records when smaller.
    """
    degree = {}
    for edge in edges:
        for v in edge:
            degree[v] = degree.get(v, 0) + 1
    delta = max(degree.values(), default=0)
    size = min(n, len(edges))
    cost = r * (r + 1) * delta
    for m in range(1, n // r + 1):
        if cost * (m - 1) >= size:
            break
        if matching_overflow(n, r, m, cap):
            size = cost * (m - 1)
            break
    return r**size


class WideEdit(Exception):
    """The local table promise failed. This does not certify overflow."""


def joint_cap(vertices, r, old, new, cap, local_limit=None):
    """Return the joint net difference or None if the output exceeds cap.

    Polynomial for fixed r and bounded local edit degree. With a specified
    local_limit, raise WideEdit when a required local list exceeds this
    separate resource limit. The unrestricted fallback can be exponential.
    """
    V = frozenset(vertices)
    all_rows = set(map(frozenset, combinations(V, r)))
    missing = [all_rows-old, all_rows-new]

    def changes():
        direct = set()
        for i, edits in enumerate((old-new, new-old)):
            for seed in edits:
                for t in lists(V, missing[i], r, cap, seed):
                    direct.add((i, t))
                    if len(direct) > cap:
                        raise Overflow
        for i, t in direct:
            yield '-+'[i], t
            local = [f for f in missing[1-i] if f <= t]
            if matching_overflow(len(V), r, packing_bound(local, r), cap):
                raise Overflow
            safe = local_capacity(len(V), r, local, cap)
            budget = safe if local_limit is None else min(safe, local_limit)
            try:
                children = lists(t, local, r, budget)
            except Overflow as exc:
                if local_limit is None or local_limit > safe:
                    raise
                raise WideEdit from exc
            for s in children:
                if maximal(lambda a: all(not f <= a for f in missing[1-i]), V, s):
                    yield '+-'[i], s

    try:
        return bounded(changes(), cap)
    except Overflow:
        return None
