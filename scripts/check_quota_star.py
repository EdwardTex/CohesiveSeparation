"""Test rank descent on short links with multiplicative and uniform quotas."""
from fractions import Fraction
from itertools import product
from math import prod
from random import Random

from check_face_branch import subsets
from check_part_gap import tags, test_table


def project(rows, colors, weights, a, h, scale):
    q = len(weights)
    requests = {j: scale*prod(weights[i] for i in j) for j in subsets(range(q), h)}
    high = {w for f in rows for w in subsets(f, a+h+1)}
    old = test_table(colors, q, a+1, a+h+1, high)(requests)
    if not old:
        return None
    active = set().union(*old)
    lost = set().union(*(set(range(q))-tags(colors, f) for f in rows))
    used = [{x for x in active if colors[x] == i} for i in range(q)]
    i = max(lost, key=lambda j: Fraction(len(used[j]), weights[j]))
    v = min(used[i], key=lambda z: sum(z in f for f in rows))
    size = len(used[i])
    original = [x for x in old if v in x]

    def check(count):
        clones = list(range(len(colors), len(colors)+count))
        small = [f-{v} | {z} for f in rows if v in f for z in clones]
        assert len(small) < len(rows)
        low = {w for f in small for w in subsets(f, a+h)}
        actual = test_table(colors+[i]*count, q, a, a+h, low)(requests)
        projected = {u for x in original for z in clones for u in subsets(x-{v} | {z}, a)}
        return projected <= actual

    assert check(size)
    return check(1)


def main():
    rng = Random(11)
    count = naive = 0
    for q, a, h in [(3, 0, 1), (4, 1, 1), (4, 0, 2), (5, 1, 2), (5, 0, 3)]:
        for w, scale in [([2]*q, 1), ([1]*q, 2), ([1, 2]+[1]*(q-2), 1)]:
            colors = [i for i in range(q) for _ in range(2)]
            all_rows = [frozenset(2*i+x[i] for i in j) for j in subsets(range(q), q-1)
                        for x in product(range(2), repeat=q)]
            all_rows = sorted(set(all_rows), key=sorted)
            for k in range(9):
                rows = [f for f in all_rows if rng.random() >= k/14]
                if rows:
                    result = project(rows, colors, w, a, h, scale)
                    if result is not None:
                        count += 1
                        naive += int(not result)
    assert naive > 0
    print(f'PASS. {count} viable projections, including {naive} failures without copies.')


if __name__ == '__main__':
    main()
