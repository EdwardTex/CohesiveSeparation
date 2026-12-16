"""Check swap bounds from row families and from actual oriented graphs."""
from collections import Counter, defaultdict
from itertools import combinations, count, product
from math import comb, prod

from check_face_anchor import faces, maximal
from check_face_branch import subsets
from check_face_cube import peel
from check_face_shadow import cliques
from check_face_thresholds import live
from check_face_width import powerset, width


def extensions(rows):
    choices = defaultdict(list)
    for w in rows:
        for x in w:
            choices[w-{x}].append(w)
    return choices


def rigid(rows, b, k):
    # Components are recovered from exchanges only, without using a partition.
    edges = defaultdict(set)
    for options in extensions(rows).values():
        for u, v in combinations(options, 2):
            x, = u-v
            y, = v-u
            edges[x].add(y)
            edges[y].add(x)
    parts = {frozenset(g | {x}) for x, g in edges.items()}
    assert sum(map(len, parts)) == len(frozenset.union(*parts))
    assert all(len(g) == b+k-1 for g in parts)
    assert rows == {frozenset.union(*p) for p in product(*(subsets(g, b) for g in parts))}


def ledger(rows, k, b):
    a = k-1
    m = len(next(iter(rows)))
    choices = extensions(rows)
    picked = defaultdict(set)
    for w in rows:
        for x in w:
            options = sorted((v for v in choices[w-{x}] if v != w), key=sorted)
            assert len(options) >= a
            for t in options[:a]:
                y, = t-w
                picked[t, x].add(y)
    assert all(len(r) <= b for r in picked.values())
    assert sum(map(len, picked.values())) == a*m*len(rows)
    by_prefix = defaultdict(list)
    for w in rows:
        for fixed in powerset(w):
            by_prefix[fixed].append(w)
    volumes = {}
    for fixed, current in sorted(by_prefix.items(), key=lambda x: -len(x[0])):
        ranks = [len(positions-fixed) for (w, x), positions in picked.items() if fixed <= w]
        n = m-len(fixed)
        assert sum(ranks) == len(current)*a*n
        value = prod(comb(a+r, r) for r in ranks)
        assert value <= len(current)**(a*len(current))
        children = prod(volumes[fixed | {y}] for y in frozenset.union(*current)-fixed)
        assert value**n * prod(r**r for r in ranks) == children * prod((r+a)**r for r in ranks)
        volumes[fixed] = value
    assert len(rows)**b >= comb(a+b, b)**m
    if len(rows)**b == comb(a+b, b)**m:
        rigid(rows, b, k)
        return 1
    return 0


def exhaustive():
    # Width of the downward closure suffices here. Also test the smallest
    # width compatible with the rows, allowing unused faces.
    cases = equal = 0
    for m in range(1, 5):
        for rows in powerset(list(subsets(range(5), m))):
            if len(rows) < 2:
                continue
            kmax = min(map(len, extensions(rows).values()))
            if kmax < 2:
                continue
            points = frozenset.union(*rows)
            small = {x for w in rows for x in powerset(w)}
            high = width(points, small)
            low = max(min(len(y) for y in powerset(x) if y not in small)
                      for x in subsets(points, m+1))
            for b in sorted({low-1, high-1}):
                for k in range(2, kmax+1):
                    cases += 1
                    equal += ledger(rows, k, b)
    return cases, equal


def directed(rows, arcs, k):
    m = len(next(iter(rows)))
    choices = extensions(rows)
    assert min(map(len, choices.values())) >= k
    by_prefix = defaultdict(list)
    for w in rows:
        for fixed in powerset(w):
            by_prefix[fixed].append(w)
    root = 1
    for fixed, current in by_prefix.items():
        scores = Counter()
        ways = defaultdict(list)
        for w in current:
            for x in w-fixed:
                for t in choices[w-{x}]:
                    ways[x, t].append(w)
        for (x, t), sources in ways.items():
            assert len(sources) in (1, 2)
            for w in sources:
                scores[w, x] += 2//len(sources)
                if len(sources) == 2:
                    y, = t-w
                    a = w-{x}
                    i, j = [sum((v, u) in arcs for v in a) for u in (x, y)]
                    assert abs(i-j) == 1
        for x in frozenset.union(*current)-fixed:
            assert sum(scores[w, x] for w in current) <= 2*len(current)
        n = m-len(fixed)
        value = prod(2*len(choices[w-{x}])*s for (w, x), s in scores.items() if x in w)
        assert value <= (2**n * len(current))**(2*len(current))
        if not fixed:
            root = value
    assert (3*k*k)**(len(rows)*m) <= root
    assert (3*k*k)**m <= (2**m*len(rows))**2


def orientations():
    pairs = list(combinations(range(5), 2))
    counts = Counter()
    for flags in product(range(3), repeat=len(pairs)):
        arcs = {e if f == 1 else e[::-1] for e, f in zip(pairs, flags) if f}
        family = faces(range(5), arcs)
        m = max(map(len, family))
        tops = [tuple(sorted(w)) for w in family if len(w) == m]
        for k in count(2):
            rows = peel(tops, m-1, k)
            if not rows:
                break
            directed({frozenset(w) for w in rows}, arcs, k)
            counts[k] += 1
    return dict(counts)


def cycles(k, n):
    ids = count()
    c = (k+1)//2
    # rev stores the pairs whose arc runs against increasing vertex IDs.
    arcs, rev, points = set(), set(), set()
    for _ in range(n):
        groups = [[next(ids) for _ in range(i)] for i in (c, c, k-c)]
        for j, part in enumerate(groups):
            arcs.update(product(points, part))
            arcs.update(product(part, groups[(j+1) % 3]))
        rev.update(product(groups[0], groups[2]))
        points.update(sum(groups, []))
    rows = maximal(faces(points, arcs))
    assert len(rows) == (c*(2*k-c))**n
    assert all(len(w) == 2*n for w in rows)
    directed(rows, arcs, k)
    return rows, rev


def switch(name, p, rows, rev=None, *, k=4, q=1, part_size=None):
    # Add p independent classes. Only one transversal is absent.
    a = k if part_size is None else part_size
    m, = {len(w) for w in rows}
    s = p+m
    start = 1+max(frozenset.union(*rows))
    parts = [range(start+a*i, start+a*(i+1)) for i in range(p)]
    edit = frozenset(g[0] for g in parts)
    tops = {row | set(t) for t in product(*parts) for row in rows}
    records = {e for w in tops for e in subsets(w, p)}
    expected = {edit | row for row in rows}
    row = next(iter(rows))
    port = (edit-{min(edit)}) | frozenset(sorted(row)[:m-q+1])

    vertices = range(start+p*a)

    def snapshot(recs):
        if p == 3:
            layers = cliques(recs, p, s)
            assert not layers[s+1]
            # Below arity p every set is feasible. A same-part pair can
            # remain maximal in BOTH snapshots, so include those faces.
            short = {w for i in range(p) for w in subsets(vertices, i)}
            return short.union(*layers.values())
        arcs = {e[::-1] if e in rev else e for e in map(lambda z: tuple(sorted(z)), recs)}
        return faces(vertices, arcs)

    old = snapshot(records-{edit})
    new = snapshot(records)
    assert port in old
    before, after = maximal(old), maximal(new)
    assert before <= after and after-before == expected
    assert {w for w in after if len(w) >= p} == tops
    original = sum(port < w for w in old if len(w) == s)
    changed = sum(port < w for w in new if len(w) == s)
    assert original < k <= changed
    if q == 1:
        assert (original, changed) == (k-1, k)
    assert all(any(x < e for e in records-{edit}) for x in subsets(edit, p-1))
    low, high = [live(f, s-q, s, k) for f in (old, new)]
    assert port in high-low and low <= high
    print(f'PASS. {name}, r={s-q}, s={s}, k={k}, {len(records)} records, '
          f'{len(expected)} births, zero losses, designated old object promoted.')
    return records, edit, (original, changed)


def comparison():
    # Rank gap one, support four, four external positions.
    ordinary = {frozenset(range(i, i+4)) for i in range(0, 16, 4)}
    boxes = {frozenset(v) for v in product(*ordinary)}
    assert len(boxes) == 256 and ledger(boxes, 4, 1)
    uniform = {x | y for x in subsets(range(5), 2) for y in subsets(range(5, 10), 2)}
    assert len(uniform) == 100 and ledger(uniform, 4, 2)
    oriented, rev = cycles(4, 2)
    assert len(oriented) == 144
    switch('3-uniform', 3, uniform)
    switch('directed', 2, oriented, rev)
    switch('ordinary', 2, boxes, set())
    for k in (2, 3, 5):
        cycles(k, 2)
    for b, k in ((3, 3), (3, 4), (4, 3)):
        g = b+k-1
        rows = {x | y for x in subsets(range(g), b) for y in subsets(range(g, 2*g), b)}
        assert ledger(rows, k, b)


if __name__ == '__main__':
    cases, equal = exhaustive()
    print(f'PASS. {cases} row/width/support cases, {equal} equalities with recovered groups.')
    print('PASS. 59049 oriented graphs, supported cases by level', orientations())
    comparison()
    print('PASS. Four external positions at support four give 100, 144 and 256.')
