"""A two-input monotone system compiled into unlabelled uniform records.

The dense fixed cliques can be summarized exactly by their shared points
and the multiplicity of records containing both. See docs/BLEND.md.
"""
from collections import defaultdict
from itertools import combinations
from math import comb


def subsets(points, k):
    return map(frozenset, combinations(points, k))


def logical(free, lines, on):
    alive = set(range(len(free)))
    while True:
        paid = {(x, j) for e, (x, j, y) in enumerate(lines) if e in on and y in alive}
        new = {x for x in alive if all(j in free[x] or (x, j) in paid for j in (0, 1))}
        if new == alive:
            return new
        alive = new


def subdivisions(free, lines):
    """Length four even for loops and parallel occurrences."""
    gates, arcs, switches = list(free), [], []
    for x, j, y in lines:
        a = len(gates)
        gates.extend([{1}, {1}, {1}])
        switches.append(len(arcs)+1)
        arcs.extend([(x, j, a), (a, 0, a+1), (a+1, 0, a+2), (a+2, 0, y)])
    return gates, arcs, switches


class Host:
    def fresh(self, n):
        self.next += n
        return list(range(self.next-n, self.next))

    def bridge(self, a, b, size):
        self.cliques.append((a, b, size))

    def pair(self, a, b, size):
        z, = self.fresh(1)
        self.bridge(a, z, size)
        self.bridge(b, z, size)

    def block(self, points, guarded):
        main = set(subsets(points, self.p))
        self.main.append(main)
        if guarded:
            for a, b in combinations(points, 2):
                self.pair(a, b, self.size)
        return main

    def __init__(self, p, free, lines, switches=(), size=None, bridge_size=None):
        self.p, self.next, self.size = p, 0, size
        self.main, self.cliques, self.holes = [], [], {}
        self.fillers = set()
        self.wires = len(free)
        h = bridge_size or size or 3*p-3
        gates = [self.fresh(p+1) for _ in free]
        for v, block in enumerate(gates):
            self.block(block, size)
            for j in free[v]:
                self.pair(block[2*j], block[2*j+1], h)
        for i, (x, j, y) in enumerate(lines):
            a, b = gates[x][2*j:2*j+2]
            c, d = gates[y][0], gates[y][2]
            u, v, *rest = self.fresh(p-1)
            points = [a, u, c, v, *rest]
            self.bridge(b, u, h)
            self.bridge(d, v, h)
            main = self.block(points, size)
            if i in switches:
                missing = frozenset(points[1:])
                self.holes[i] = missing
                if size:
                    for old in main-{missing}:
                        backup = old | set(self.fresh(1))
                        self.fillers.update(set(subsets(backup, p))-{old})

    def records(self, on):
        return (set().union(*self.main, self.fillers)
                - {e for i, e in self.holes.items() if i not in on})

    def expand(self):
        records = set()
        for a, b, h in self.cliques:
            records.update(subsets([a, b]+self.fresh(h-2), self.p))
        return records

    def weights(self):
        weights = {frozenset([a, b]): comb(h-2, self.p-2) for a, b, h in self.cliques}
        assert len(weights) == len(self.cliques)
        return weights

    def expected(self, alive, on, lines):
        chosen = set(alive)
        chosen.update(self.wires+i for i, (x, _, y) in enumerate(lines)
                      if i in on and x in alive and y in alive)
        return set().union(*(self.main[i] for i in chosen))


def relations(records, p, fixed):
    """Enumerate every actual simplex and every possible intersection triangle."""
    supersets, by_point = defaultdict(set), defaultdict(set)
    for f in records:
        for r in subsets(f, p-1):
            supersets[r].add(f)
    candidates = {a | b for bucket in supersets.values() for a, b in combinations(bucket, 2)}
    faces = {c: set(subsets(c, p)) for c in candidates if all(e in records for e in subsets(c, p))}
    cofaces, pairs = defaultdict(list), defaultdict(list)
    for group in faces.values():
        for e in group:
            cofaces[e].append(group)
    for e in records | fixed.keys():
        for v in e:
            by_point[v].add(e)
    for e in records:
        neighbors = set().union(*(by_point[v] for v in e))-{e}
        for f, g in combinations(neighbors, 2):
            if f & g and not e & f & g:
                pairs[e].append((f, g, fixed.get(f, 1)*fixed.get(g, 1)))
    return faces, cofaces, pairs


def peel(records, cofaces, pairs, threshold, fixed):
    live = set(records)
    while True:
        use = live | fixed.keys()
        nxt = {e for e in live if any(group <= live for group in cofaces[e])
               and sum(w for f, g, w in pairs[e] if f in use and g in use) >= threshold}
        if nxt == live:
            return live
        live = nxt

def compile_gates(demands, links, switches, *, direct=False):
    """Turn the shared keyed compiler's OR/AND gates into bounded-degree ports."""
    children = [[] for _ in demands]
    for x, y in links:
        children[x].append(y)
    free = [({1} if k == 1 else set()) for k in demands]
    lines, controlled = [], []
    for i, (k, sons) in enumerate(zip(demands, children)):
        if k == 2:
            assert len(sons) + (i in switches) == 2
            lines.extend((i, j, y) for j, y in enumerate(sons))
        else:
            assert k == 1
            if len(sons) > 2:
                acc = sons[0]
                for y in sons[1:-1]:
                    u = len(free)
                    free.append({1})
                    lines.extend([(u, 0, acc), (u, 0, y)])
                    acc = u
                sons = [acc, sons[-1]]
            lines.extend((i, 0, y) for y in sons)
    if direct:
        # QuietHost binds private terminals directly to port zero. The
        # other request must remain separate so that no suffix reads alone.
        readers = set(switches)
        lines = [(x, 1 if x in readers else j, y) for x, j, y in lines]
    else:
        for x in switches:
            controlled.append(len(lines))
            lines.append((x, 1, switches[0]))

    # Bound references by chaining private copies, each with one user.
    last = {}
    for i, (x, j, y) in enumerate(lines.copy()):
        if y in last:
            u = len(free)
            free.append({1})
            lines.append((u, 0, last[y]))
            lines[i] = x, j, u
            last[y] = u
        else:
            last[y] = y
    gates, arcs, middle = subdivisions(free, lines)
    return gates, arcs, list(switches) if direct else [middle[i] for i in controlled]
