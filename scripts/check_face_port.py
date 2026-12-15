"""Enumerate five local optima and attach their physical support blocks."""
from itertools import combinations, count, product

from check_face_branch import peel, subsets


def local(p, b):
    # r = p+1, s = p+3, k = 3. Link vertices start after E.
    e = frozenset(range(p))
    pool = range(p, p+(6 if b in (6, 8) else b))
    if b <= 5:
        link = [frozenset(p+(i+j) % b for j in range(3)) for i in range(b)]
    elif b == 7:
        link = [t for t in subsets(pool, 3)
                if all((x-y) % 7 not in (1, 6) for x, y in combinations(t, 2))]
    else:
        link = [frozenset(t) for t in product(*[pool[i:i+2] for i in (0, 2, 4)])
                if b == 8 or len({(x-p) % 2 for x in t}) == 2]
    tops = {e | t for t in link}
    records = {a for w in tops for a in subsets(w, p)}
    # Derive all maximal births from p-tuples, including short ones.
    faces = [e | a for n in range(len(pool)+1) for a in subsets(pool, n)
             if all(f in records for f in subsets(e | a, p))]
    assert {w for w in faces if not any(w < z for z in faces)} == tops
    assert len(tops) == b
    assert all(sum(x in w for w in tops) >= 3 for x in pool)
    assert all(e <= w for w in subsets(set(pool) | e, p+3)
               if all(a in records for a in subsets(w, p)))
    return e, tops


def check(p, b):
    e, tops = local(p, b)
    r, s = p+1, p+3
    old = {x for w in tops for x in subsets(w, r) if not e <= x}
    # Reproduce the failed star and one-point exchange in FaceBranch.port.
    outside = set().union(*tops)-e
    candidates = set()
    for v in outside:
        star = {w for w in tops if v in w}
        assert 0 < len(star) < b
        ports = set()
        for z in outside-{v}:
            x = e | {z}
            contribution = sum(x <= w for w in star)
            if 0 < contribution < 3:
                t = (x-{min(e)}) | {v}
                assert t in old
                assert {w for w in tops if t <= w} == {w for w in star if x <= w}
                ports.add(t)
        assert ports
        candidates.update(ports)
    t = (max if b == 8 else min)(candidates, key=lambda x: sum(x <= w for w in tops))
    delta = sum(t <= w for w in tops)
    assert 1 <= delta < 3
    fixed = set()
    fresh = count(100)

    def extend(x):
        w = x | frozenset(next(fresh) for _ in range(s-len(x)))
        fixed.add(w)
        return w

    def protect(x, level):
        # For q=2 a balanced binary block gives four supports per face.
        # Use this smaller block on the always-protected side. The two
        # tested ports still have degree at most three outside level two.
        groups = [[v, next(fresh)] for v in x]
        groups.append([next(fresh), next(fresh)])
        groups.append([next(fresh)] if level == 2 else [next(fresh), next(fresh)])
        fixed.update(map(frozenset, product(*groups)))

    def unit(x):
        w = extend(x)
        for z in subsets(w, r):
            if z != x:
                protect(z, 3)

    wire = extend(t)
    y = next(x for x in subsets(wire, r) if x != t)
    for z in subsets(wire, r):
        if z not in (t, y):
            protect(z, 3)
    # Every other old link face has at most two local witnesses.
    for z in old:
        assert sum(z <= w for w in tops) <= 2
        protect(z, 2 if z == t else 3)
    for _ in range(2-delta):
        unit(t)
    for w in tops:
        for x in e:
            extend(w-{x})
    assert all(not e <= w for w in fixed)
    assert all(any(w-{x} < v for v in fixed) for w in tops for x in e)
    # The logical side can supply one or two witnesses for Y.
    protect(y, 2)
    for ready in (False, True):
        unit(y)
        before, _ = peel(fixed, r)
        after, _ = peel(fixed | tops, r)
        assert before[t] == before[y] == 2
        assert after[t] == after[y] == 2+ready
        gains = {x for x in after if not e <= x and after[x] > before.get(x, 0)}
        assert gains == ({t, y} if ready else set())
    print('PASS.', b, 'births, local contribution', delta, 'and both wire states.')


if __name__ == '__main__':
    for p, b in [(4, 4), (3, 5), (3, 6), (2, 7), (2, 8)]:
        check(p, b)
