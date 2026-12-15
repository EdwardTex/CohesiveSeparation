"""Audit balance, conflict groups, rank growth and the five-cycle exception."""
from collections import Counter
from itertools import combinations, count, product
from math import comb
from random import Random

from check_face_branch import subsets
from check_face_cube import facets, peel
from check_face_shadow import HostFaces
from check_face_thresholds import check_host
from check_face_width import encode, powerset, recover, width


def balance(q, k):
    m = q+1
    n = next(n for n in count(m+1) if comb(n-1, q) >= k)
    points = range(n)
    b = (n*k+m-1)//m
    rows = set(list(subsets(points, m))[:b])
    deg = Counter(x for t in rows for x in t)
    swaps = 0
    while min(deg[x] for x in points) < k:
        x, y = max(points, key=deg.__getitem__), min(points, key=deg.__getitem__)
        assert deg[x] > k
        row = next(t for t in rows if x in t and y not in t and (t-{x}) | {y} not in rows)
        rows.remove(row)
        rows.add((row-{x}) | {y})
        deg[x] -= 1
        deg[y] += 1
        swaps += 1
    assert len(rows) == b and all(sum(x in t for t in rows) >= k for x in points)
    if n <= 8:
        family = {v for t in rows for v in powerset(t)}
        w = width(points, family)
        assert (m+1)*k <= w*comb(n-1, q)
        if n == m+2:
            assert (w <= m) == (2*k <= m*m)
        p = max(w, 2)
        anchor = frozenset(range(n, n+p))
        assert recover(encode(anchor, frozenset(points), family), anchor, points) == family
    return swaps


def local_checks(n, edges):
    all_faces = facets(n, edges)
    m = max(map(len, all_faces))
    top = [w for w in all_faces if len(w) == m]
    hits = skipped = cases = 0
    for d in range(1, m):
        q = m-d
        for k in range(2, len(top)+1):
            live = peel(top, d, k)
            if not live:
                break
            cases += 1
            c = next(i for i in count(2) if i**q >= k)
            rows = list(map(frozenset, live))
            used = frozenset.union(*rows)
            conflict = {x: {y for y in used if tuple(sorted((x, y))) not in edges}
                        for x in used}  # closed, including x
            assert len(used) >= d*c+q
            if k > (c-1)*c**(q-1):
                assert len(used) >= c*m
            if q >= 2 and k > (c-1)**2*c**(q-2):
                assert len(used) >= c*m-1
            if q == 2 and k in (5, 6):
                assert len(all_faces) >= k*3**d
            if k == c**q:
                assert len(rows) >= c**m
            # Every complete group must either be met or have a short blocking set.
            groups = [a for a in subsets(used, c) if all(a <= conflict[x] for x in a)]
            if not groups:
                assert len(used) >= (c+1)*m-3*q*(c-1)
            for a in groups:
                missed = next((t for t in rows if not t & a), None)
                if missed:
                    blockers = {min(conflict[x] & missed) for x in a}
                    assert all(not set(u) & a for u in all_faces if blockers <= set(u))
                    skipped += 1
            if any(not a & t for a in groups for t in rows):
                continue
            chosen, rest = [], set(used)
            for a in groups:
                if a <= rest:
                    chosen.append(a)
                    rest -= a
            assert len(used) >= (c+1)*m-3*q*(c-1)-len(chosen)
            bans = [set.union(*(conflict[x] for x in a))-a for a in chosen]
            for t in rows:
                # A separate external blocker may be chosen for each row.
                assert sum(bool(y & t) for y in bans) <= 3*(q-1)
            hits += 1
    return cases, hits, skipped


def example(m, c, core):
    # Complement components are complete groups, with at most one exception.
    offset = 5 if core == 'cycle' else 0
    sizes = [c]*(m-2 if offset else m)
    if core == 'small':
        sizes[0] -= 1
    parts = []
    for s in sizes:
        parts.append(set(range(offset, offset+s)))
        offset += s
    edges = {(x, y) for x, y in combinations(range(offset), 2)
             if not any({x, y} <= p for p in parts)
             and not (y < 5 and core == 'cycle' and y-x not in (1, 4))}
    return offset, edges


def check_remainder(c):
    # Enumerate triangle-free graphs on 2c-1 vertices with minimum degree c-1.
    # Settle each vertex before considering edges to the next one.
    n = 2*c-1
    adj = [set() for _ in range(n)]
    outcomes = Counter()

    def visit(x):
        if x == n:
            edges = sum(map(len, adj))//2
            if edges == c*(c-1):
                assert any(len(adj[i]) == c and
                           all(len(adj[j]) == c-1 and adj[j] == set(range(n))-adj[i]
                               for j in adj[i]) for i in range(n))
            else:
                assert c == 3 and edges == 5 and all(len(a) == 2 for a in adj)
            outcomes[edges] += 1
            return
        choices = [y for y in range(x+1, n) if adj[x].isdisjoint(adj[y])]
        for size in range(max(0, c-1-len(adj[x])), len(choices)+1):
            for more in combinations(choices, size):
                for y in more:
                    adj[y].add(x)
                    adj[x].add(y)
                if all(len(adj[i])+n-x-2 >= c-1 for i in range(x+1, n)):
                    visit(x+1)
                for y in more:
                    adj[y].remove(x)
                    adj[x].remove(y)

    visit(0)
    assert outcomes[c*(c-1)] == comb(n, c)
    if c == 3:
        assert outcomes[5] == 12
    return sum(outcomes.values())


def constructions():
    checks = 0
    for q in (2, 3):
        for c in range(2, 6):
            for core in ['full', 'small']+(['cycle'] if c == 3 else []):
                factor = {'full': c*c, 'small': c*(c-1), 'cycle': 5}[core]
                k = factor*c**(q-2)
                for d in range(3):
                    n, edges = example(d+q, c, core)
                    rows = facets(n, edges)
                    assert len(rows) == k*c**d and all(len(r) == d+q for r in rows)
                    assert len(peel(rows, d, k)) == len(rows)
                    checks += 1
    print(f'PASS. {checks} rank extensions at maximal claimed support.')
    for core, b in [('cycle', 15), ('small', 18)]:
        n, edges = example(3, 3, core)
        anchor = frozenset([0, 1])
        rows = {anchor.union(x+2 for x in t) for t in facets(n, edges)}
        check_host(HostFaces(2, 5, count(n+2)), 'graph-'+core, 3, 5, 5, anchor, rows, set(), b)


if __name__ == '__main__':
    swaps = sum(balance(q, k) for q in range(1, 6) for k in range(2, 46))
    print(f'PASS. 225 balanced families, {swaps} exchanges.')
    counts = Counter()
    rng = Random(239)
    graphs = 0
    for n in range(2, 14):
        pairs = list(combinations(range(n), 2))
        tests = product((False, True), repeat=len(pairs)) if n <= 6 else (
            [rng.random() < .78 for _ in pairs] for _ in range(120))
        for flags in tests:
            edges = {e for e, f in zip(pairs, flags) if f}
            for i, z in enumerate(local_checks(n, edges)):
                counts[i] += z
            graphs += 1
    assert min(counts.values()) > 0
    print(f'PASS. {graphs} graphs, {counts[0]} supported cases, {counts[1]} with every group hit, '
          f'{counts[2]} skipped groups.')
    total = sum(check_remainder(c) for c in range(2, 6))
    print(f'PASS. {total} labelled triangle-free remainders through nine vertices.')
    constructions()
