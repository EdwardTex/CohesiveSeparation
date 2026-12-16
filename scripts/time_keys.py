"""Event link constructions. Edges carry a time and a direction/sign bit."""
from collections import Counter, defaultdict
from itertools import combinations, product


def event(u, v, t, bit=0):
    return min(u, v), max(u, v), t, bit


def ports(n, arcs, d, strict=False, copies=2):
    """The last arc is the feedback arc. Slots belong to physical endpoints."""
    degree = Counter()
    graph, link = set(), set()
    start = copies

    def attach(v, time):
        for x in range(copies):
            graph.add(event(x, v, time))
        return event(0, v, time)

    center = 1
    roots = [attach(start + i, center) for i in range(n)]
    for j, arc in enumerate(arcs):
        m = attach(start + 3*n + j, center)
        for side, v in enumerate(arc):
            p = start + (1 + side)*n + v
            assert degree[p] < 2
            width = d if strict else d+1
            time = degree[p]*width
            degree[p] += 1
            spoke = attach(p, time)
            for other in (m, roots[v]):
                stamp = width-time if strict else (center if other == roots[v] else time)
                base = event(other[1], p, stamp)
                graph.add(base)
                link.add(frozenset((other, spoke, base)))
    return graph, link, m, roots[0]


def rows(graph, radius, strict=False, signed=False):
    """Independently group by physical pair and join the three event lists."""
    by_pair = defaultdict(list)
    higher = defaultdict(set)
    for e in graph:
        by_pair[e[:2]].append(e)
        higher[e[0]].add(e[1])
    for a, b in by_pair:
        for c in higher[a] & higher[b]:
            for edges in product(by_pair[a, b], by_pair[a, c], by_pair[b, c]):
                times = {e[2] for e in edges}
                if max(times)-min(times) > radius or (strict and len(times) != 3):
                    continue
                i, j, k = (e[3] for e in edges)
                color = i ^ j ^ k if signed else int(not (i == k != j))
                yield frozenset(edges), color


def peel(graph, triangles, needs, keys):
    """One key function per demand, or None for event-triple counting."""
    live = set(graph)
    while True:
        supplied = defaultdict(set)
        for tri, color in triangles:
            if tri <= live:
                role = 0 if len(needs) == 1 else color
                for e in tri:
                    if keys[role] is None:
                        key = tri
                    else:
                        third, = {v for f in tri for v in f[:2]} - set(e[:2])
                        key = keys[role](third)
                    supplied[e, role].add(key)
        bad = {e for e in live if any(len(supplied[e, i]) < b for i, b in enumerate(needs))}
        if not bad:
            return live
        live -= bad


class Tiles:
    """Use global parts 0,1,2 to stamp all triangles with dates 0,1,2."""

    def __init__(self, signed, size):
        self.signed, self.size = signed, size
        self.parts = {}
        self.edges = set()

    def node(self, side):
        v = len(self.parts)
        self.parts[v] = side % 3
        return v

    def edge(self, u, v, bit):
        # bit is relative to u,v for directions. Zero means u -> v.
        assert self.parts[u] != self.parts[v]
        t = 3-self.parts[u]-self.parts[v]
        e = event(u, v, t, bit ^ int(not self.signed and u > v))
        self.edges.add(e)
        return e

    def protect(self, group, w, bit):
        side = self.parts[group[0]]
        colors = range(2 if self.signed else 3)
        step = (self.parts[w]-side) % 3
        # Use cyclic order for the template, including its boundary.
        left, right = ((bit, 0) if step == 1 else (0, bit)) if self.signed else (
            0, bit ^ int(step == 2))
        pools = [[[self.node(side+i) for _ in range(self.size)]
                  for _ in colors] for i in range(3)]
        pools[step][right][0] = w
        pools[0][left].extend(group)
        for i, a, b in product(range(3), colors, colors):
            for u, v in product(pools[i][a], pools[(i+1) % 3][b]):
                self.edge(u, v, a if self.signed else int(a != b))

    def guard(self, us, vs, bit, role):
        w = self.node(3-self.parts[us[0]]-self.parts[vs[0]])
        if self.signed:
            a, b = 0, bit ^ role
        else:
            a, b = 1-bit, bit ^ role
        self.protect(us, w, a)
        self.protect(vs, w, b)


def classify(types, allowed):
    """Return the first pair of incomparable rows visible from one type."""
    table = {a: {(b, c) for b, c in product(types, repeat=2)
                 if tuple(sorted((a, b, c))) in allowed} for a in types}
    for p in types:
        for a, b in combinations(types, 2):
            left, right = table[a]-table[b], table[b]-table[a]
            fan = [[c for v, c in table[p] if v == u] for u in (a, b)]
            if left and right and all(fan):
                return p, (a, b), [min(f) for f in fan], [min(left), min(right)]
    return None


def typed_ports(n, arcs, fork):
    """Physical reduction for any non-chain symmetric predicate."""
    center, slots, fans, choices = fork
    edges = set()
    degree = Counter()
    serial = iter(range(2 + 3*n, 2 + 3*n + 5*len(arcs)))

    def spoke(v, color):
        edges.add(event(1, v, color))
        first = event(0, v, color)
        edges.add(first)
        return first

    roots = [spoke(2+v, center) for v in range(n)]
    for arc in arcs:
        mid = spoke(next(serial), center)
        for side, v in enumerate(arc):
            p = 2+n+v+n*side
            i = degree[p]
            degree[p] += 1
            m, r = choices[i]
            spoke(p, slots[i])
            u = spoke(next(serial), m)[1]
            w = spoke(next(serial), slots[i])[1]
            edges.update([event(roots[v][1], p, fans[i]), event(p, u, r),
                          event(u, w, r), event(w, mid[1], fans[i])])
    return edges, mid, roots[0]


def compressed_core(types, allowed, spokes, bases, quota=2):
    """Recover a link core through ordinary endpoint cores, for chain tables.

    Spokes are (endpoint, symbol), bases are (u, v, symbol). This reference
    implementation materializes the link, unlike the logspace decision proof.
    """
    groups = {a: {a} for a in types}
    views = {a: set() for a in types}
    for a, b, c in product(types, repeat=3):
        if tuple(sorted((a, b, c))) in allowed:
            views[a].add((b, c))
            groups[a].add(b)
    for k in types:
        for a in types:
            if k in groups[a]:
                groups[a].update(groups[k])
    reps = {}
    for u, a in sorted(spokes):
        key = u, min(groups[a])
        if key in reps:
            old = views[reps[key][1]]
            if views[a] <= old:
                continue
            if not old <= views[a]:
                raise ValueError("incomparable spokes")
        reps[key] = u, a
    neighbors = defaultdict(set)
    for u, v, c in bases:
        for a, b in product(types, repeat=2):
            if (b, c) in views[a]:
                neighbors[u, a].add((v, b))
                neighbors[v, b].add((u, a))
    live = set(reps.values())
    while True:
        kept = {s for s in live if len(neighbors[s] & live) >= quota}
        if live == kept:
            return {s for s in spokes if len(neighbors[s] & live) >= quota}
        live = kept
