"""Bounded births with one post-edit peer. See docs/FACET-ROWS.md.

Executable specification for graphs and p-uniform inputs. Python containers
stand in for direct addressing and intrusive lists in the RAM proof.
"""

from itertools import combinations, product
from math import comb


def subsets(points, size):
    return map(frozenset, combinations(points, size))


def seeds(points, cap):
    for i in range(cap + 1):
        yield from subsets(points, i)


class FacetIndex:
    def __init__(self, points, p, records, cap):
        assert p >= 2 and cap >= 1
        self.points = frozenset(points)
        self.p, self.cap = p, cap
        self.initial = set(map(frozenset, records))
        self.record_count = len(self.initial)
        self.name = {v: v for v in self.points}
        self.bucket = {v: {v} for v in self.points}
        self.changes = dict.fromkeys(self.points, 0)
        self.links, self.table = {}, {}
        for root in self.initial:
            link = self.links[root] = self.extensions(root)
            for missing in seeds(link, cap - 1):
                facets = self.small(root, link - missing)
                self.table[root, missing] = None if facets is None else [
                    (f, self.loss_table(root, f)) for f in facets]

    def face(self, s):
        return all(t in self.initial for t in subsets(s, self.p))

    def extensions(self, s):
        return frozenset(v for v in self.points - s if self.face(s | {v}))

    def small(self, root, live):
        found = set()
        for seed in seeds(live, self.cap - 1):
            if not self.face(root | seed):
                continue
            f = seed | (self.extensions(root | seed) & live)
            if self.face(root | f):
                # Any further extension would already belong to f.
                found.add(f)
                if len(found) > self.cap:
                    return None
        for seed in seeds(live, len(found)):
            if self.face(root | seed) and not any(seed <= f for f in found):
                return None
        return found

    def loss_table(self, root, f):
        result = set()
        for omitted in root:
            remain = root - {omitted} | f
            for mark in root:
                for old in self.points:
                    before = remain if mark == omitted else (remain - {mark}) | {old}
                    if len(before) < len(remain) or not self.extensions(before):
                        result.add((omitted, mark, old))
        return result

    def delta(self, v):
        """Net participation change from preload, only on capped histories."""
        if self.changes is None:
            raise ValueError("a previous step exceeded the cap")
        return self.changes[v]

    def overflow(self):
        self.changes = None
        return None

    def insert(self, edit, x, peer):
        """Assumes one fresh record and matching post-stars. None means overflow."""
        edit = frozenset(edit)
        old, mark = self.name[x], self.name[peer]
        self.bucket[old].remove(x)
        self.name[x] = mark
        self.bucket[mark].add(x)
        root = frozenset(self.name[v] for v in edit)
        self.record_count += 1
        need = (len(self.links[root]) + self.cap - 1) // self.cap
        if comb(self.p + need, self.p) > self.record_count:
            return self.overflow()
        missing = set()
        for name in self.links[root]:
            if not self.bucket[name]:
                missing.add(name)
                if len(missing) >= self.cap:
                    return self.overflow()
        row = self.table[root, frozenset(missing)]
        if row is None:
            return self.overflow()
        count = 0
        for facet, _ in row:
            copies = 1
            for a in facet:
                copies *= len(self.bucket[a])
                if copies + count > self.cap:
                    return self.overflow()
            count += copies
            if count > self.cap:
                return self.overflow()
        births, losses = [], []
        for facet, test in row:
            for choice in product(*(self.bucket[a] for a in facet)):
                solution = edit.union(choice)
                births.append(solution)
                losses.extend(solution - {v} for v in edit
                              if (self.name[v], mark, old) in test)
        if self.changes is not None:
            for group, sign in ((births, 1), (losses, -1)):
                for s in group:
                    for v in s:
                        self.changes[v] += sign
        return births, losses


def host(p, rows, peers=1, width=None):
    """All holes closed except the permanent diagonal and each returned edit."""
    d = peers + 2
    assert p >= 2 and peers > 0
    cols = set().union(*rows)
    width = len(cols) + 2 if width is None else width
    assert width >= max(map(len, rows))
    pads = [('z', i) for i in range(width + p*d + 1)]
    pool = cols.union(pads)
    vertices, records = set(pool), set(subsets(pool, p))
    steps = []
    for i, row in enumerate(rows):
        block = set(row).union(pads[:width-len(row)])
        groups = [[(i, j, k) for k in range(d)] for j in range(p)]
        holes = [frozenset(g[k] for g in groups) for k in (0, d-1)]
        for g in groups:
            vertices.update(g)
        for k in range(1, p+1):
            for positions in combinations(groups, k):
                for body in product(*positions):
                    for extra in subsets(block, p-k):
                        e = extra.union(body)
                        if e not in holes:
                            records.add(e)
        steps.append((holes[0], groups[0][0], groups[0][1], block))
    return vertices, records, steps
