"""Exact searches at fixed positive missing-color quotas, retaining color names.
Colors 0..q-1 are exterior. The inserted record has colors q..q+e-1.
A None in a search result means that the requested cutoff was exceeded.
"""
from collections import Counter
from itertools import product
from math import comb, factorial

from check_face_branch import subsets
from check_gap_budget import layers, realizable
from check_part_link import columns, orientable
from check_part_gap import tags, test_table


def cone(rows, colors, e, a, h, q, t):
    """First exempt every old object. Then pin only potential recipients."""
    p = q+e
    r = e+a
    s = r+h
    palette = set(range(p))
    points = colors+list(range(q, p))
    key = frozenset(range(len(colors), len(points)))
    top = {w for f in rows for w in subsets(f | key, s)}
    fresh = {w for w in top if key <= w}
    old = {x for w in fresh for x in subsets(w, r) if not key <= x}
    upper = test_table(points, p, r, s, fresh)(t, old)
    candidates = {w for w in fresh if all(x in upper for x in subsets(w, r))}
    ports = {x for w in candidates for x in subsets(w, r) if not key <= x}
    peel = test_table(points, p, r, s, top)
    response = peel(t, ports)
    active = {w for w in top if all(x in response for x in subsets(w, r))}
    assert candidates == fresh & active
    bad = []
    for x in ports:
        count = Counter(tags(points, w-x) for w in active if x <= w)
        for j in subsets(palette-tags(points, x), h):
            if count[j] < t.get(j, 1):
                bad.append((x, j, count[j]))
    assert bool(bad) == bool(ports-peel(t))
    return bool(candidates), bad


def cover(q, h, t):
    """Multiplicity of the omitted color of each independent short facet."""
    requests = [(set(range(q))-j, t.get(j, 1)) for j in subsets(range(q), h)]
    k = max(n for _, n in requests)
    # An optimal solution never needs an omission count greater than k.

    def find(i, left, x):
        if not left:
            if all(sum(x[z] for z in out if z < i) >= n for out, n in requests):
                return x+[0]*(q-i)
            return None
        if left > (q-i)*k:
            return None
        if any(sum(x[z] for z in out if z < i)+min(left, k*sum(z >= i for z in out)) < n
               for out, n in requests):
            return None
        for value in range(min(k, left), -1, -1):
            ans = find(i+1, left-value, x+[value])
            if ans:
                return ans

    for size in range(max(k, h+1), (h+1)*k+1):
        counts = find(0, size, [])
        if counts:
            return counts
    raise AssertionError('missing disjoint construction')


def short_zero(q, h, t, e):
    colors, rows = [], []
    for j, count in enumerate(cover(q, h, t)):
        for _ in range(count):
            start = len(colors)
            colors += [i for i in range(q) if i != j]
            rows.append(frozenset(range(start, len(colors))))
    viable, bad = cone(rows, colors, e, 0, h, q, t)
    assert viable and bad
    return len(rows)


def instances(e, a, h, q, size, short, directed):
    """Facet rows up to same-color vertex relabeling and row permutations."""
    cols = list(columns(size, 1, (h+1 if short else 1) if a else 1))

    def visit(c, rows, colors):
        if c == q:
            if max(map(len, rows)) < a+h or any(
                    x <= y for i, x in enumerate(rows) for j, y in enumerate(rows) if i != j):
                return
            f = layers(rows, q)
            if directed:
                if not orientable(colors, {tuple(sorted(x)) for x in f[2]}, rows):
                    return
            elif not realizable(f, colors, e):
                return
            yield rows, colors
            return
        for blocks in cols:
            masks = [0]*size
            for k, block in enumerate(blocks):
                for i in block:
                    masks[i] = len(colors)+1+k
            # With identical prefixes put new vertices first, omissions last.
            if any(rows[i] == rows[i+1] and (not masks[i], masks[i]) > (not masks[i+1], masks[i+1])
                   for i in range(size-1)):
                continue
            nxt = [frozenset(x | ({z-1} if z else set())) for x, z in zip(rows, masks)]
            if short and any(len(x) == q for x in nxt):
                continue
            yield from visit(c+1, nxt, colors+[c]*len(blocks))
    yield from visit(0, [frozenset() for _ in range(size)], [])


def budgets(e, a, h, q, t, limit=None, short=False, directed=False):
    """Return survival, promotion and global flag reduction budgets."""
    assert e >= 2 and a >= 0 and h >= 1 and q >= a+h+1
    assert not directed or e == 2
    assert all(len(j) == h and j <= set(range(q+e)) and n >= 1 for j, n in t.items())
    ext = set(range(q))
    d = max(t.get(j, 1) for j in subsets(ext, h))

    def truncate(*result):
        return tuple(b if limit is None or b <= limit else None for b in result)

    if not short and d > 1 and a == 0:
        return truncate(d, d, d)
    if short and a == 0:
        b = short_zero(q, h, t, e)
        return truncate(b, b, b)
    if not short and d == 1:
        endpoints = set(range(q, q+e))
        common = endpoints.intersection(*(j for j in t if t[j] > 1))
        k = max([1]+list(t.values()))
        alpha = a+2 if len(common) == e and k <= e else 1
        gamma = a+2 if k <= len(common)+1 else 1
        return truncate(1, alpha, gamma)
    cap = factorial(a+h)*comb(q, a+h)*d**(a+h)
    end = cap if limit is None else min(cap, limit)
    beta = None
    for size in range(max(d, a+h+1 if short else 1), end+1):
        for rows, colors in instances(e, a, h, q, size, short, directed):
            ok, bad = cone(rows, colors, e, a, h, q, t)
            if ok and beta is None:
                beta = size
            if bad:
                return beta, beta, size
    return beta, beta, None


def main():
    j = frozenset
    assert budgets(2, 1, 1, 3, {j([1]): 2}, 4) == (2, 2, 4)
    assert budgets(2, 1, 1, 3, {j([1]): 2}, 3, directed=True) == (2, 2, 3)
    assert budgets(2, 1, 1, 3, {j([1]): 2, j([3]): 2}, 2) == (2, 2, 2)
    assert budgets(2, 1, 1, 3, {}, 6, short=True) == (6, 6, 6)
    assert budgets(2, 1, 2, 4, {j([0, 1]): 2}, 2) == (2, 2, None)
    pair = j([3, 4])
    for k, expected in enumerate([(1, 2, 2), (1, 2, 2), (1, 1, 2), (1, 1, 1)], 1):
        assert budgets(2, 0, 2, 3, {pair: k}) == expected
    assert budgets(2, 0, 2, 3, {j([0, 1]): 2}, 2) == (2, 2, 2)
    # Exact set-cover formula and a physical cone at its optimum.
    for q in range(2, 6):
        for h in range(1, q):
            for k in range(1, 5):
                t = {x: k for x in subsets(range(q), h)}
                b = short_zero(q, h, t, 2)
                assert b == k+h*((k+q-h-1)//(q-h))
    for values in product([1, 2, 3], repeat=3):
        t = dict(zip(subsets(range(3), 2), values))
        assert short_zero(3, 2, t, 3) == sum(values)
    print('PASS. Search, single-facet regimes, 40 uniform and 27 mixed short-cover budgets.')


if __name__ == '__main__':
    main()
