"""Enumerate all downward closed families on five named vertices."""
from itertools import combinations
from math import comb

from check_caps import labels


def families(n):
    if not n:
        return [frozenset(), frozenset([frozenset()])]
    prior = families(n-1)
    # Split a family into its deletion and its link at the last vertex.
    return [base.union(x | {n-1} for x in link)
            for base in prior for link in prior if link <= base]


def maxima(faces):
    return {x for x in faces if not any(x < y for y in faces)}


def peel(faces, r, s):
    return labels((x for x in faces if len(x) == r),
                  (set(map(frozenset, combinations(w, r))) for w in faces if len(w) == s))


def main():
    n = 5
    systems = families(n)
    assert len(systems) == 7581
    budgets = local = checks = 0
    # Three blocks meet exactly on the two edited vertices. For r=3
    # and s=4 this exceeds the global budget but each block has
    # a private new triple. Add extensions to prevent losses.
    wings = [frozenset([0, 1, j, j+1]) for j in (2, 4, 6)]
    extra = [(f-{x}) | {8+2*i+x} for i, f in enumerate(wings) for x in (0, 1)]
    example = frozenset(frozenset(y) for f in wings+extra for t in range(5)
                        for y in combinations(f, t))
    for faces in systems+[example]:
        new = maxima(faces)
        for e in faces:
            if len(e) < 2:
                continue
            before = {w for w in faces if not e <= w}
            old = maxima(before)
            born = new-old
            assert born == {f for f in new if e <= f}
            for r in range(len(e), n):
                for s in range(r+1, n+1):
                    witnesses = [w for w in faces if len(w) == s and e <= w]
                    if not witnesses:
                        continue
                    separates = all(any(all(not x <= f or w <= f for f in born)
                                        for x in faces if len(x) == r and e <= x <= w)
                                    for w in witnesses)
                    if len(born) <= r-len(e)+1:
                        budgets += 1
                        assert separates
                    elif separates:
                        local += 1
                    if not separates:
                        continue
                    post = peel(faces, r, s)
                    for x in post:
                        if e <= x:
                            assert post[x] == max(comb(len(f)-r, s-r) for f in born if x <= f)
                    if old <= new:
                        pre = peel(before, r, s)
                        assert all(pre[x] == post[x] for x in pre)
                    checks += 1
    assert checks == budgets+local and budgets and local
    print('PASS.', len(systems), 'families plus a larger example,', budgets, 'budget cases and',
          local, 'additional case under the local condition.')


if __name__ == '__main__':
    main()
