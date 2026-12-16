"""Audit the bounded profile reduction and the third support range at c=3."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from random import Random

from check_face_cube import facets, peel
from check_face_swaps import switch


def profile(rows, q, k, c):
    """Greatest set satisfying the quotas for every number of free positions."""
    m = len(rows[0])
    while rows:
        counts = Counter(s for row in rows for j in range(min(m, q)+1)
                         for s in combinations(row, m-j))
        bad = {s for s, n in counts.items() if n*c**q < k*c**(m-len(s))}
        if not bad:
            return rows
        rows = [w for w in rows if not any(set(s) <= set(w) for s in bad)]
    return []


def cycle(i, n):
    return {tuple(sorted((i+j, i+(j+1) % n))) for j in range(n)}


def low(m, deficit):
    """All unions of paths and cycles up to isomorphism before the rank test."""
    n = 3*m-deficit

    def visit(i, least):
        if i == n:
            yield set()
        for size in range(least, n-i+1):
            for tail in visit(i+size, size):
                yield tail | {(j, j+1) for j in range(i, i+size-1)}
                if size >= 4:
                    yield tail | cycle(i, size)
    for edges in visit(0, 1):
        fs = facets(n, set(combinations(range(n), 2))-edges)
        if max(map(len, fs)) == m:
            yield edges


def kernels():
    """At positive rank, c*m-2 or c*m-1 vertices and no conflict triangle."""
    yield 0, 0, set()
    for m in range(1, 6):
        for e in (1, 2):
            for edges in low(m, e):
                yield m, 3*m-e, edges
        # With a degree-three point, pin it. The residue has exactly
        # 3*(m-1)-2 points and maximum degree two. Its three neighbors
        # are independent. Each has at most two neighbors in the residue.
        if m < 2:
            continue
        n = 3*m-1
        r = n-4
        for base in low(m-1, 2):
            choices = [a for s in range(3) for a in combinations(range(r), s) if a not in base]
            for attach in combinations_with_replacement(choices, 3):
                edges = base | {(x, r+i) for i, a in enumerate(attach) for x in a}
                edges |= {(r+i, n-1) for i in range(3)}
                adj = [{i} for i in range(n)]
                for x, y in edges:
                    adj[x].add(y)
                    adj[y].add(x)
                if max(map(len, adj)) > 4:
                    continue
                yield m, n, edges


def answer(q, k):
    if (q == 3 and k <= 10) or 81*k <= 25*3**q:
        return Fraction(25, 81)
    if 3*k <= 3**q:
        return Fraction(1, 3)
    if 27*k <= 10*3**q:
        return Fraction(10, 27)
    return Fraction(4, 9)


def classify():
    data = []
    examined = 0
    for m, n, h in kernels():
        examined += 1
        fs = facets(n, set(combinations(range(n), 2))-h)
        if max(map(len, fs)) != m:
            continue
        full = [r for r in fs if len(r) == m]
        if set().union(*full) != set(range(n)):
            continue
        data.append((m, n, len(fs), full))
    # At m=5 and q=3 both remaining pins are available. Test the
    # all-depth argument with the original support, without profile quotas.
    for m, n, count, rows in data:
        if m == 5:
            assert not peel(rows, 2, 9)
    print(f'PASS. {examined:,} candidate graphs before the rank test.')
    tests = 0
    for q in range(3, 7):
        for k in range(8*3**(q-3)+1, 12*3**(q-3)+1):
            costs = []
            for m, n, count, rows in data:
                kept = profile(rows, q, k, 3)
                if kept and len(set().union(*kept)) == n:
                    costs.append(Fraction(count, 3**m))
            assert min(costs) == answer(q, k), (q, k, min(costs))
            tests += 1
    print(f'PASS. Third range at c=3, {tests} supports across gaps 3 through 6.')


def links(n, edges):
    fs = facets(n, edges)
    m = max(map(len, fs))
    rows = [row for row in fs if len(row) == m]
    tests = 0
    for q in range(1, m+1):
        for k in range(2, len(rows)+1):
            current = peel(rows, m-q, k)
            if not current:
                break
            c = 2
            while c**q < k:
                c += 1
            h = max(i for i in range(q) if (c-1)**i*c**(q-i) >= k)
            used = set().union(*current)
            closed = {x: {y for y in used if tuple(sorted((x, y))) not in edges} for x in used}
            size = len(used)
            t = size+h-c*m
            assert t >= 0
            groups = [set(s) for s in combinations(used, c) if all(set(s) <= closed[x] for x in s)]
            free = [s for s in groups if all(closed[x] == s for x in s)]
            if not groups:
                assert (c+1)*m <= size+h+max(q, 2*h)
            if t < m-q:
                assert len(free) >= m-2*h-t*(1+(c+1)*(c+t))
            core = profile(rows, q, k, c)
            if core:
                if m >= q:
                    assert set(core) <= set(current)
                points = set().union(*core)
                if not any(s <= points for s in groups):
                    assert (c+1)*m <= len(points)+3*h
                if m <= q:
                    assert core == profile(rows, q+1, k*c, c)
            tests += 1
    return tests


def hosts():
    # Interleave labels so the designated old object takes one point per cycle.
    cycle_rows = {frozenset((2*i, 2*((i+1) % 5))) for i in range(5)}
    twin = {a | {x+1 for x in b} for a, b in product(cycle_rows, repeat=2)}
    snapshots = []
    for k in (9, 10):
        records, edit, counts = switch('two pentagons', 2, twin, set(), k=k, q=3, part_size=3)
        snapshots.append((records, edit))
        assert counts == (8, 12)
    assert snapshots[0] == snapshots[1]
    for g in (3, 4):
        # Number by position on the cycle, then by cycle.
        # The designated object pins one point in every pentagon.
        pentagons = [[(g*i+j, g*((i+1) % 5)+j) for i in range(5)] for j in range(g)]
        rows = {frozenset(x for pair in w for x in pair) for w in product(*pentagons)}
        support = 5*2**(g-1)
        assert len(rows) == 5**g
        _, _, counts = switch(f'{g} pentagons', 2, rows, set(),
                              k=support, q=g+1, part_size=3)
        assert counts == (2*2**g, 3*2**g)
    # At q=4 the same normalized support requires a different graph.
    for k, parts in [(27, [1, 3, 3, 3]), (31, [2, 2, 3, 3])]:
        sets = []
        for i, size in enumerate(parts):
            start = sum(parts[:i])
            sets.append(range(start, start+size))
        rows = {frozenset(v) for v in product(*sets)}
        # Put a largest part first, so pinning its first point leaves k/3 or more.
        perm = {x: (x+3) % sum(parts) for x in range(sum(parts))}
        rows = {frozenset(perm[x] for x in w) for w in rows}
        switch('product', 2, rows, set(), k=k, q=4, part_size=3)
    rows = {frozenset((i, (i+1) % 5, x, y))
            for i in range(5) for x in (5, 6) for y in (7, 8, 9)}
    switch('one pentagon', 2, rows, set(), k=30, q=4, part_size=3)


if __name__ == '__main__':
    for g in range(1, 51):
        for extra in range(7):
            # Number of extensions indexed by the number of free positions.
            ways = [1]
            for block in [[1, 2, 5]]*g + [[1, 3]]*extra:
                ways = [min(ways[free-j]*y for j, y in enumerate(block)
                            if 0 <= free-j < len(ways))
                        for free in range(len(ways)+len(block)-1)]
            k = 5*2**(g-1)
            assert ways[g+1] == k
            assert 3**(g-1+extra)*k*5**(g-1) == ways[-1]*6**(g-1)
    print('PASS. 350 products through 50 pentagons, including free positions.')
    classify()
    total = graphs = 0
    rng = Random(528)
    for n in range(1, 13):
        pairs = list(combinations(range(n), 2))
        masks = product(range(2), repeat=len(pairs)) if n <= 6 else (
            [rng.random() < .7 for _ in pairs] for _ in range(40))
        for mask in masks:
            total += links(n, {p for p, b in zip(pairs, mask) if b})
            graphs += 1
    print(f'PASS. {graphs:,} ordinary graphs, {total:,} supported links.')
    hosts()
