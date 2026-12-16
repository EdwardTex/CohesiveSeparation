"""Mutual unit demands on one connected simple type graph.

Templates and hosts are adjacency lists. Nodes of type a are (a, serial).
Small reference solvers include an independent oracle for full transversals.
"""
from collections import deque
from itertools import product


def graph(nodes, edges):
    g = {u: set() for u in nodes}
    for u, v in edges:
        assert u != v
        g[u].add(v)
        g[v].add(u)
    return g


def classify(h):
    """Return parallel class and global / membership peer cuts."""
    todo = [next(iter(h))]
    seen = set(todo)
    for a in todo:
        assert a not in h[a]
        for b in h[a]:
            assert a in h[b]
            if b not in seen:
                seen.add(b)
                todo.append(b)
    if len(seen) != len(h):
        raise ValueError("classify one component at a time")
    cycles = sum(map(len, h.values())) // 2 - len(h) + 1
    hard = any(len(h[a]) > 1 and len(h[b]) > 1 for a in h for b in h[a])
    return ("AC0", "NL", "P")[min(cycles, 2)], int(hard), int(len(h) >= 3)


def peel(h, g):
    left = set(g)
    while True:
        nxt = {u for u in left if h[u[0]] <= {v[0] for v in g[u] & left}}
        if left == nxt:
            return left
        left = nxt


def messages(h, g):
    states = {(u, b) for u in g for b in h[u[0]]}

    def passes(u, b):
        return all(any(v[0] == j and (v, u[0]) in states for v in g[u])
                   for j in h[u[0]] - {b})

    while True:
        nxt = {(u, b) for u, b in states if passes(u, b)}
        if nxt == states:
            return {u for u in g if passes(u, None)}
        states = nxt


def choices(h, g):
    """Enumerate by brute force, independently of the support equations."""
    for xs in product(*[[v for v in g if v[0] == i] for i in h]):
        f = dict(zip(h, xs))
        if all(f[j] in g[f[i]] for i in h for j in h[i]):
            yield xs


def triangle_spokes(h, g):
    """Peel spokes and base edges separately. Only required pairs count."""
    spokes = set(g)
    base = {frozenset((u, v)) for u in g for v in g[u] if v[0] in h[u[0]]}
    while True:
        seen = {u: set() for u in spokes}
        nxt = set()
        for edge in base:
            u, v = edge
            if u in spokes and v in spokes:
                nxt.add(edge)
                seen[u].add(v[0])
                seen[v].add(u[0])
        new = {u for u in spokes if seen[u] == h[u[0]]}
        if (new, nxt) == (spokes, base):
            return new
        spokes, base = new, nxt


class TreeStream:
    """From empty, each true message is published once per incident edge."""

    def __init__(self, h, nodes):
        if classify(h)[0] != 'AC0':
            raise ValueError("tree required")
        self.h = h
        self.g = graph(nodes, ())
        self.sent = set()
        self.live = set()
        self.todo = deque()
        self.missing = {u: set(h[u[0]]) for u in self.g}
        for u in self.g:
            self._publish(u)

    def _publish(self, u):
        missing = self.missing[u]
        if not missing:
            self.live.add(u)
        for b in self.h[u[0]]:
            if missing <= {b} and (u, b) not in self.sent:
                self.sent.add((u, b))
                self.todo.extend((u, v) for v in self.g[u] if v[0] == b)

    def insert(self, x, y):
        assert y not in self.g[x] and y[0] in self.h[x[0]]
        for u, v in ((x, y), (y, x)):
            self.g[u].add(v)
            if (u, v[0]) in self.sent:
                self.todo.append((u, v))
        old = len(self.live)
        while self.todo:
            u, v = self.todo.popleft()
            if u[0] in self.missing[v]:
                self.missing[v].remove(u[0])
                self._publish(v)
        return len(self.live) != old


def matrix(h, a, b, edges, rows, cols, size, left, right=None):
    """All b switches open for membership. The global layout uses both sides."""
    assert b in h[a] and left in h[a] - {b}
    assert right is None or right in h[b] - {a}
    nodes = [(i, n) for i in h for n in range(size if i in (a, b) else 1)]
    e = [((a, i), (b, j)) for i, j in edges]
    for i in h:
        if i in (a, b):
            continue
        for j in h[i] - {a, b}:
            e.append(((i, 0), (j, 0)))
        for c, switch, selected in ((a, left, rows), (b, right, cols)):
            if c in h[i]:
                for n in range(size):
                    if i != switch or n in selected:
                        e.append(((c, n), (i, 0)))
    return graph(nodes, e)


def twisted(h, a, b, size):
    """Return the two-sheet witness and the single missing equal-bit edge."""
    assert b in h[a] and a != b
    nodes = [(i, (bit, d)) for i in h for bit in (0, 1) for d in range(size)]
    edges = ((x, y) for x in nodes for y in nodes if y[0] in h[x[0]]
             and (x[1][0] != y[1][0]) == ({x[0], y[0]} == {a, b}))
    return graph(nodes, edges), ((a, (0, 0)), (b, (0, 0)))


def routes(h):
    """Select the gate state and one (NL) or two (P) returning type walks."""
    degree = {a: len(h[a]) for a in h}
    queue = [a for a in h if degree[a] < 2]
    for a in queue:
        for b in h[a]:
            degree[b] -= 1
            if degree[b] == 1:
                queue.append(b)
    core = {i for i in h if degree[i] >= 2}
    if not core:
        raise ValueError("cyclic template required")
    a = max(core, key=degree.get)
    b, *forward = h[a] & core
    out = []
    for c in forward[:2]:
        paths, seen = [(a, c)], {(a, c)}
        for path in paths:
            x, y = path[-2:]
            if (x, y) == (b, a):
                out.append(path)
                break
            for z in (h[y] & core) - {x}:
                if (y, z) not in seen:
                    paths.append((*path, z))
                    seen.add((y, z))
        else:
            raise AssertionError("missing return")
    return out


def feedback(h, bits):
    """Wire a two-input gate and a feedback root, leaving one edge missing."""
    paths = routes(h)
    a = paths[0][0]
    g = graph([(i, 0) for i in h],
              (((i, 0), (j, 0)) for i in h for j in h[i]))

    def add(u, v):
        g[u].add(v)
        g[v].add(u)

    def fresh(i, exempt):
        u = (i, len(g))
        g[u] = set()
        for j in h[i] - set(exempt):
            add(u, (j, 0))
        return u

    def wire(p, q, path, cut=False):
        prev = p
        first = None
        for i, j in zip(path[1:-1], path[2:]):
            u = fresh(i, [j])
            if first is None:
                first = u
            if not cut or prev != p:
                add(prev, u)
            prev = u
        add(prev, q)
        return first

    root = fresh(a, [paths[0][1]])
    output = fresh(a, [p[1] for p in paths])
    for i, bit in enumerate(bits):
        leaf = fresh(a, [paths[0][1]])
        if bit:
            wire(leaf, root, paths[0])
        wire(output, leaf, paths[i % len(paths)])
    first = wire(root, output, paths[0], cut=True)
    return g, (root, first)
