"""Enumerate maximal solutions on integer vertices. All sets are frozensets.

Use pairs(adj), signed(sign) or tournament(arc) to get a feasibility test
and a local candidate generator for prefix(). Use triples(edges) for the
3-uniform case. A single edit must relax exactly one forbidden set E.
"""
from collections import deque
from itertools import combinations


def greedy(ok, order, seed):
    for v in order:
        if v not in seed and ok(seed | {v}):
            seed = seed | {v}
    return seed


def maximal(ok, domain, s):
    return ok(s) and all(not ok(s | {v}) for v in domain - s)


def prefix(vertices, ok, local, required=frozenset()):
    """Visit a productive prefix tree with an explicit DFS stack."""
    if not ok(required):
        return
    order = sorted(vertices - required)
    stack = [(0, required)]
    while stack:
        i, s = stack.pop()
        if i == len(order):
            yield s
            continue
        x = order[i]
        domain = required.union(order[:i])
        for t in set(local(s, x)):
            if (required <= t and maximal(ok, domain | {x}, t)
                    and greedy(ok, reversed(order[:i]), t & domain) == s):
                stack.append((i + 1, t))


def pairs(adj):
    def ok(s):
        return all(adj(i, j) for i, j in combinations(s, 2))

    def local(s, x):
        yield s
        yield frozenset(i for i in s if adj(i, x)) | {x}
    return ok, local


def signed(sign):
    """Symmetric sign(i,j) is 0 (positive), 1 (negative) or None."""
    def tags(s):
        root = min(s)
        return {i: 0 if i == root else sign(root, i) for i in s}

    def ok(s):
        if not s:
            return True
        f = tags(s)
        return None not in f.values() and all(
            sign(i, j) == f[i] ^ f[j] for i, j in combinations(s, 2))

    def local(s, x):
        yield s
        f = tags(s) if s else {}
        for b in (0, 1):
            yield frozenset(i for i in s if sign(i, x) == f[i] ^ b) | {x}
    return ok, local


def tournament(arc):
    """Use strict arcs only. A digon is forbidden inside a tournament."""
    def before(i, j):
        return arc(i, j) and not arc(j, i)

    def order(s):
        return sorted(s, key=lambda i: sum(before(j, i) for j in s if j != i))

    def ok(s):
        return all(before(i, j) for i, j in combinations(order(s), 2))

    def local(s, x):
        yield s
        seq = order(s)
        for p in range(len(seq) + 1):
            yield (frozenset(i for i in seq[:p] if before(i, x)) |
                   frozenset(i for i in seq[p:] if before(x, i)) | {x})
    return ok, local


def triples(edges):
    """Return feasibility and an incremental enumerator, with a visited set."""
    def ok(s):
        return all(frozenset(t) in edges for t in combinations(s, 3))

    def generate(vertices, required=frozenset()):
        if not ok(required):
            return
        order = sorted(vertices)
        start = greedy(ok, order, required)
        seen = {start}
        queue = deque([start])
        yield start
        while queue:
            s = queue.popleft()
            for x in vertices - s:
                link = pairs(lambda i, j: frozenset((i, j, x)) in edges)
                for t in prefix(s, *link, required):
                    u = greedy(ok, order, t | {x})
                    if u not in seen:
                        seen.add(u)
                        queue.append(u)
                        yield u
    return ok, generate


def delta(vertices, ok, generate, edit, reverse=False):
    """ok and generate describe the more permissive snapshot in either direction."""
    def old(s):
        return not edit <= s and ok(s)

    for s in generate(vertices, edit):
        yield ('-' if reverse else '+'), s
        for x in edit:
            t = s - {x}
            if maximal(old, vertices, t):
                yield ('+' if reverse else '-'), t


def biclique_losses(rows, cols, x, y):
    """Old adjacency maps for disjoint shores, including isolated vertices."""
    def side(adj, a, b):
        order = sorted(adj)
        bad = [adj[i] for i in order if i != a and b not in adj[i]]
        stack = [(adj[a], 0)]
        while stack:
            r, start = stack.pop()
            if any(r <= row for row in bad):
                continue
            yield r | frozenset(i for i in order if r <= adj[i])
            for k in range(start, len(order)):
                z = r & adj[order[k]]
                if z != r and not any(z <= adj[j] and not r <= adj[j]
                                      for j in order[:k]):
                    stack.append((z, k + 1))
    yield from side(rows, x, y)
    yield from side(cols, y, x)
