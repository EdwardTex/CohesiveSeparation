"""Expand the high-degree attachments and peel every record in two small hosts."""
from collections import defaultdict
from heapq import heappop, heappush
from itertools import combinations, count, product


def peel(edges):
    inc = defaultdict(set)
    for e in edges:
        for v in e:
            inc[v].add(e)
    queue = []
    for v in inc:
        heappush(queue, (len(inc[v]), v))
    core = {}
    level = 0
    while queue:
        d, v = heappop(queue)
        if v in core:
            continue
        level = max(level, d)
        core[v] = level
        for e in inc[v]:
            for w in e:
                if w not in core:
                    inc[w].remove(e)
                    heappush(queue, (len(inc[w]), w))
    return core


def large(edges, s, k):
    # Start at each present s-face. Only vertices greater than its maximum
    # can extend it when it consists of the first s points of a target.
    links = defaultdict(set)
    for e in edges:
        links[e[:-1]].add(e[-1])
    for e in edges:
        pool = set.intersection(*(links[a] for a in combinations(e, s-1)))
        for more in combinations(sorted(pool), k-s):
            if all(face in edges for face in combinations(e + more, s)):
                return True
    return False


def check(s):
    ids = count()

    def fresh(n):
        return tuple(next(ids) for _ in range(n))

    anchors = fresh(s-2)
    a, b, x, y, z = fresh(5)
    options = [anchors + e for e in ((a, x), (b, y), (b, z))]
    base = set()
    for t in (y, z):
        base.update(combinations(anchors + (a, b, x, t) + fresh(1), s))
    base.difference_update(options)
    d = len(base) + 4
    for i, v in enumerate((a, b)):
        degree = sum(v in e and (i == 0 or a not in e) for e in base)
        for _ in range(d + 3*i - degree):
            base.add((v,) + fresh(s-1))
    k = max(d+6, max(sum(v in e for e in base) for v in set().union(*base))+3)
    fixed = set().union(*base) - {a, b}
    for v in sorted(fixed):
        left = (v,) + fresh(k-1)
        right = fresh(k)
        rest = [fresh(k) for _ in range(s-2)]
        base.update((left[i], w) + tuple(part[i] for part in rest)
                    for i, w in product(range(k), right))
    snapshots = {}
    for mask in product((0, 1), repeat=3):
        edges = base.union(e for e, bit in zip(options, mask) if bit)
        core = peel(edges)
        bit, u, v = mask
        assert core[a] == d + bit and core[b] == d + 3 + u + v
        assert all(core[w] == k for w in core if w not in (a, b))
        assert large(edges, s, s + 3) == bool(bit and (u or v))
        snapshots[mask] = core
    for start in (0, 1):
        init = snapshots[(start,)*3]
        for mask, core in snapshots.items():
            changed = {j for w in core for j in range(1, k+1)
                       if (init[w] >= j) != (core[w] >= j)}
            expected = {d+i for i, q in zip((1, 4, 5),
                        (mask[0], sum(mask[1:]) >= 1, sum(mask[1:]) >= 2)) if q != start}
            assert changed == expected
    print(f'PASS. Rank {s}, {len(base)} permanent records, 8 snapshots, both directions.')


if __name__ == '__main__':
    for rank in (2, 3):
        check(rank)
