"""Small exact kernel search and independent tests of the section construction."""
from collections import Counter
from itertools import combinations, product
from math import prod


def parameters(q, k):
    m = 2
    while m**q < k:
        m += 1
    a = next(i for i in range(q+1) if m**i*(m-1)**(q-i) >= k)
    return m, a, (k+m**a-1)//m**a


def section(rows, k, m, d=None):
    """Test all kernel patterns, or only size-d patterns in the physical link."""
    while rows:
        previous = len(rows)
        for j in (range(len(rows[0])+1) if d is None else [d]):
            weight = m**j if d is None else 1
            if weight >= k:
                break
            for axes in combinations(range(len(rows[0])), j):
                keys = [tuple(row[i] for i in axes) for row in rows]
                counts = Counter(keys)
                rows = [r for r, key in zip(rows, keys) if counts[key]*weight >= k]
                if not rows:
                    return []
        if len(rows) == previous:
            return rows
    return []


def solve(p, q, k):
    """Exhaustive, for tiny instances only. Enumerate bans of widths 2..p.
    Domains of size 1..m account for all unary bans up to relabelling.
    """
    m, _, _ = parameters(q, k)
    best = m**q
    for sizes in product(range(1, m+1), repeat=q):
        if prod(sizes) < k:
            continue
        parts = [[(i, x) for x in range(n)] for i, n in enumerate(sizes)]
        partials = [frozenset(x for x in t if x is not None)
                    for t in product(*[l+[None] for l in parts])]
        partials.sort(key=len, reverse=True)
        possible = [f for f in partials if 2 <= len(f) <= p]
        masks = [sum(1 << i for i, b in enumerate(possible) if b <= f) for f in partials]
        for bans in range(1 << len(possible)):
            full = [tuple(x for _,x in sorted(f)) for f, mask in
                    zip(partials[:prod(sizes)], masks) if not mask & bans]
            if len(full) >= best or len(full) < k or not section(full, k, m):
                continue
            facets = []
            for f, mask in zip(partials, masks):
                if not mask & bans and not any(f <= u for u in facets):
                    facets.append(f)
            best = min(best, len(facets))
            if best == k:
                return best
    return best


def construct(q, k):
    m, a, z = parameters(q, k)
    b = m-1
    tail = list(product(range(b), repeat=q-a))
    holes = [x for x in tail if sum(x) % b == 0][:len(tail)-z]
    keep = [x for x in tail if x not in holes]
    assert len(keep) == z
    rows = [x+y for x in product(range(m), repeat=a) for y in keep]
    assert section(rows, k, m) == rows
    return m, rows


def physical(p, q, k, d):
    m, rows = construct(q, k)
    anchor = frozenset(range(p))
    rows = [u+v for u in product(range(m), repeat=d) for v in rows]
    assert section(rows, k, m, d) == rows
    expected = {anchor | frozenset(enumerate(row)) for row in rows}
    records = {frozenset(e) for f in expected for e in combinations(f, p)}
    # Generate the whole physical link, including partial assignments.
    parts = [sorted(set(col)) for col in zip(*rows)]
    feasible = set()
    for t in product(*[l+[None] for l in parts]):
        face = anchor | {(i,x) for i,x in enumerate(t) if x is not None}
        if all(frozenset(e) in records for e in combinations(face, p)):
            feasible.add(face)
    assert expected <= feasible
    assert all(any(f <= w for w in expected) for f in feasible)
    return len(expected)


def slices():
    # Every binary pair-constraint system on four axes. k=3, q=2,
    # d=2 is the first depth certified by the general pin argument.
    rows = list(product(range(2), repeat=4))
    pairs = list(combinations(range(4), 2))
    # A live row can be relabelled to 0000, so no ban hits it. A
    # feasible example has at least 12 rows, one ban removes four.
    tests = 0
    for bans in [()] + [((i, j, x, y),) for i,j in pairs
                        for x,y in [(0,1), (1,0), (1,1)]]:
        full = [r for r in rows if not any((r[i],r[j]) == (x,y) for i,j,x,y in bans)]
        live = section(full, 3, 2, 2)
        if live:
            assert len(full) == 16
        tests += 1
    return tests


def pins():
    # A physical pair ban straddles a prefix and the last three coordinates.
    # Remove an arbitrary additional witness from the active certificate.
    q, d, k, m = 3, 6, 3, 2
    full = [r for r in product(range(m), repeat=d+q) if not (r[0] and r[d])]
    live = full[1:]
    assert section(live, k, m, d) == live
    prefixes = set(r[:d] for r in live)
    tested = 0
    for prefix in prefixes:
        allowed = {r[d:] for r in full if r[:d] == prefix}
        fixed = {0} if prefix[0] else set()
        projected = {r[d:] for r in live if all(prefix[i] == r[i] for i in fixed)}
        assert projected and projected <= allowed
        assert set(section(list(projected), k, m)) == projected
        if fixed:
            assert not {r[d:] for r in live} <= allowed
            tested += 1
    assert tested == 32
    return len(prefixes)


def main():
    for q, high in [(1, 6), (2, 9), (3, 8)]:
        for k in range(2, high+1):
            m, a, z = parameters(q, k)
            assert solve(2, q, k) == m**a*z
    count = 0
    for q in range(1, 6):
        for k in range(2, 130):
            construct(q, k)
            count += 1
    assert physical(2, 3, 28, 1) == 112
    assert physical(3, 4, 82, 0) == 84
    assert physical(2, 2, 5, 2) == 54
    print(f'PASS. 20 exact kernels, {count} section constructions, '
          f'{slices()} binary systems, {pins()} sections and three physical links.')


if __name__ == '__main__':
    main()
