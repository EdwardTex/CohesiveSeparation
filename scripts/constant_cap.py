"""Fixed-budget circuits, simulated sequentially on explicit sets.

K is a constant for the circuit bounds. Temporary projections can outnumber
K. Only uncovered seeds are queried by the fixed-list extension procedure.
"""
from itertools import combinations

from enumerate_delta import maximal
from net_cap import Overflow, bounded
from net_delta import Search
from time_clique import time_searches, expand_times


def extend(V, ok, seed, k):
    """Recover all extensions when there are at most k, else overflow."""
    if not seed <= V or not ok(seed):
        return set()
    out = set()
    for i in range(k):
        for row in combinations(V-seed, i):
            b = seed | set(row)
            if ok(b):
                u = b | {x for x in V-b if ok(b | {x})}
                if maximal(ok, V, u):
                    out.add(u)
                    if len(out) > k:
                        raise Overflow
    # Test for any completion omitted by this list: select one point
    # outside each listed solution, then check feasibility of their union.
    for i in range(len(out)+1):
        for row in combinations(V-seed, i):
            if all(not set(row) <= s for s in out) and ok(seed | set(row)):
                raise Overflow
    return out


def missing(domain, seed, ok, local, known):
    if not known:
        if ok(seed):
            yield seed
        return
    for s in known:
        for x in domain-s:
            for w in local(s, x):
                if (seed <= w and maximal(ok, s | {x}, w)
                        and not any(w <= a for a in known)):
                    yield w


def complete(domain, seed, rules, known, k):
    """Exact if at most k missing. Otherwise signal that the promise fails."""
    ok, local = rules
    found = set(known)
    for _ in range(k):
        more = set()
        for w in missing(domain, seed, ok, local, found):
            more.update(extend(domain, ok, w, k))
            if len((found | more)-known) > k:
                raise Overflow
        if not more:
            return found
        found.update(more)
    if next(missing(domain, seed, ok, local, found), None) is not None:
        raise Overflow
    return found


def compare(V, tasks, k):
    direct = set()
    for job in tasks:
        for seed, _ in job.jobs[0]:
            for u in extend(V, job.ok, seed, k):
                direct.add((job.sign, u, job.span))
                if len(direct) > k:
                    raise Overflow
    for s, u, span in direct:
        yield s, u, span, 0
    for job in tasks:
        for seed, domain in job.jobs[1]:
            known = set()
            for s, u, _ in direct:
                if s == job.sign:
                    continue
                # Same vertex set may have stretched in the opposite
                # history. Use the local generator at the CURRENT interval.
                if not maximal(job.other, V, u) or job.ok(u):
                    continue
                for x in V-u:
                    for a in job.reverse_local(u, x):
                        c = a & domain
                        if seed <= c and maximal(job.ok, domain, c):
                            known.add(c)
            for c in complete(domain, seed, job.rules, known, k):
                if maximal(job.ok, V, c) and job.other(c) and not maximal(job.other, V, c):
                    yield job.sign, c, job.span, 1


def query(V, tasks, cap):
    try:
        return bounded(((s, u) for s, u, _, _ in compare(V, tasks, cap)), cap)
    except Overflow:
        return None


def joint_cap(vertices, kind, old, new, cap):
    V = frozenset(vertices)
    return query(V, [Search(V, kind, '-', old, new), Search(V, kind, '+', new, old)], cap)


def temporal_cap(n, H, w, g, old, new, cap):
    V, cuts, jobs, A, B = time_searches(n, H, w, g, old, new)
    try:
        answers = compare(V, jobs.values(), cap)
        return bounded(expand_times(V, cuts, A, B, w, answers), cap)
    except Overflow:
        return None


def sparse_order(positions, universe, threshold):
    """Locate sparse positions by collision-free residues or detect overflow."""
    bound = 1+threshold*(threshold-1)//2 * (universe+1).bit_length()
    for modulus in range(2, 2*bound+1):
        buckets = {i % modulus: i for i in positions}
        if len(buckets) >= threshold:
            raise Overflow
        if all(buckets[i % modulus] == i for i in positions):
            return [buckets[j] for j in sorted(buckets)]
    raise AssertionError('no separating modulus')


def uniform_cap(vertices, r, old, new, cap):
    """Fixed-rank and fixed-edit-degree simulation. Assumes r >= 3."""
    V = frozenset(vertices)
    rows = list(map(frozenset, combinations(sorted(V), r)))
    missing = [set(rows)-old, set(rows)-new]
    edits = [old-new, new-old]
    degree = max((sum(v in f for f in old ^ new) for v in V), default=0)
    factor = 4*r*r*(1+(r*(degree-1))**2)
    threshold = 1+factor*(len(V)+cap+1).bit_length()

    def valid(i, s):
        return all(not e <= s for e in missing[i])

    def answers():
        from itertools import product
        for i in (0, 1):
            for e in edits[i]:
                for t in extend(V, lambda s: valid(i, s), e, cap):
                    yield '-+'[i], t
                    indices = [j for j, f in enumerate(rows) if f <= t and f in edits[i]]
                    order = sparse_order(indices, len(rows), threshold)
                    for gone in product(*(rows[j] for j in order)):
                        s = t-set(gone)
                        if maximal(lambda a: valid(1-i, a), V, s):
                            yield '+-'[i], s
    try:
        return bounded(answers(), cap)
    except Overflow:
        return None
