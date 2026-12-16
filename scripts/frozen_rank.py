"""One-peer uniqueness, public rank lift, witness-gap transfer and grouped arms.

Vertices are 0,...,n-1. All records are frozensets. Preprocessing is
polynomial for fixed p, designed for verification rather than large hosts.
No dynamic promise checks occur in the update operation.
"""
from itertools import combinations, permutations
from typing import NamedTuple


def sets(points, size):
    return map(frozenset, combinations(points, size))


class Row(NamedTuple):
    split: bool
    watch: tuple
    early: bytearray


def pattern(records, p, base, anchors, slots, extras):
    """Find a largest feasible assignment of at most p alternate points."""
    for k in range(min(p, len(slots), len(extras)), 0, -1):
        for chosen in combinations(sorted(slots), k):
            for alt in permutations(sorted(extras), k):
                pos = dict(zip(alt, chosen))
                holes = {anchors | {y} for y in alt}

                def ok(face):
                    return (face in records or face in holes
                            or len({pos.get(v, v) for v in face}) < p)

                if all(ok(f) for f in sets(base.union(alt), p)):
                    return chosen
    return ()


class FrozenRank:
    def __init__(self, n, p, records, b=1):
        """Freeze complete (p,p+b) levels. Use the maximum gap for joint scores."""
        assert p >= 3 and b >= 1
        points = frozenset(range(n))
        self.name = list(range(n))
        self.count = [1] * n
        self.rows = {}
        for edge in records:
            slots = frozenset(v for v in points-edge
                              if all(f in records for f in sets(edge | {v}, p)))
            base = slots | edge
            split = any(f not in records for f in sets(base, p))
            for u in edge:
                anchors = edge - {u}
                early = bytearray(n)
                if split:
                    watch = ()
                elif len(slots) < max(3, 2*b):
                    watch = tuple(slots)
                else:
                    watch = pattern(records, p, base, anchors, slots, points-base)
                    for y in points-slots:
                        if anchors | {y} not in records:
                            continue
                        for w in points-base:
                            if all((anchors-{a}) | {y, w} in records for a in anchors):
                                early[w] = 1
                self.rows[u, anchors] = Row(split, watch, early)

    def insert(self, edge, x, peer):
        """Return D > 1. Index rows by fixed-length tuples in a direct RAM table."""
        w, u = self.name[x], self.name[peer]
        anchors = frozenset(self.name[v] for v in edge if v != x)
        row = self.rows[u, anchors]
        self.count[w] -= 1
        self.name[x] = u
        self.count[u] += 1
        return row.split or bool(row.early[w]) or any(self.count[i] > 1 for i in row.watch)


def lift(groups, edges, p):
    """Balanced anchor lift, before optional low-rank and intersection guards.

    Nonempty groups partition range(n). Each remains independent.
    Return public domain size, records and designated anchor set.
    """
    n, width = sum(map(len, groups)), max(map(len, groups))
    colors = dict((x, j) for j, group in enumerate(groups) for x in group)
    assert p >= 3 and set(colors) == set(range(n))
    assert all(len({colors[x] for x in edge}) == 2 for edge in edges)
    k = n + 1
    anchors = set()
    for j in range(k+p-2):
        used = len(groups[j]) if j < len(groups) else 0
        if j >= k:
            anchors.add(len(colors))
        for _ in range(width-used):
            colors[len(colors)] = j
    z = frozenset(anchors)
    records = {z | e for e in edges}
    for face in sets(colors, p):
        parts = {colors[x] for x in face}
        if len(parts) == p and not set(range(k, k+p-2)) <= parts:
            records.add(face)
    return len(colors), records, z


def raise_gap(groups, edges, h, quota):
    """Turn triangle support on a tripartite host into (2,2+h) support."""
    assert h >= 1
    n = sum(map(len, groups))
    width = max(n, quota)
    joined = range(n, n+h-1)
    host = set(edges)
    end = n+h-1
    for w in joined:
        for group in list(groups) + [[v] for v in joined if v < w]:
            parts = [list(group), [w]] + [[] for _ in range(h)]
            for part in parts:
                stop = end + width-len(part)
                part.extend(range(end, stop))
                end = stop
            for left, right in combinations(parts, 2):
                host.update(frozenset((v, u)) for v in left for u in right)
    return end, host


def intersection_arms(groups, p, threshold):
    """Permanent grouped intersection gadgets. Caller supplies a valid cap T."""
    end = sum(map(len, groups))
    records = set()

    def allocate(k):
        nonlocal end
        end += k
        return range(end-k, end)

    for pair in combinations(groups, 2):
        for _ in range(threshold):
            t, = allocate(1)
            for group in pair:
                z, = allocate(1)
                contact = frozenset((t, z, *allocate(p-3)))
                records.update(contact | {v} for v in group)
                for a, b in combinations((t, z, *allocate(threshold)), 2):
                    if (a, b) != (t, z):
                        records.add(frozenset((a, b, *allocate(p-2))))
    return records
