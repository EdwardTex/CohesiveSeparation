"""Extension-tag support. Keys are multisets of *added* vertex labels.
Physical graph examples use two-element frozensets of integer vertices.
"""
from itertools import combinations, product


def safe(labels, quota, x, peers):
    """The caller certifies that the sample consists of structural peers."""
    for i, k in enumerate(quota):
        other = {labels[v][i] for v in peers}
        if labels[x][i] not in other and len(other) < k:
            return False
    return True


def records(points, size):
    return map(frozenset, combinations(points, size))


def peel(objects, witnesses, labels, quota):
    """Independent synchronous deletion, useful even with many key collisions."""
    live = set(objects)
    if not live:
        return live
    p = len(next(iter(live)))
    rows = [(row, list(records(row, p))) for row in witnesses]
    while True:
        keys = {e: [set() for _ in quota] for e in live}
        for row, faces in rows:
            if all(f in live for f in faces):
                for f in faces:
                    for i, seen in enumerate(keys[f]):
                        seen.add(tuple(sorted(labels[v][i] for v in row-f)))
        keep = {e for e, req in keys.items() if all(len(c) >= k for c, k in zip(req, quota))}
        if keep == live:
            return live
        live = keep


def triangles(edges):
    graph = {}
    for e in edges:
        u, v = sorted(e)
        graph.setdefault(u, set()).add(v)
        graph.setdefault(v, set()).add(u)
    return [frozenset((u, v, w)) for u in graph for v in graph[u]
            if u < v for w in graph[u] & graph[v] if v < w]


def truss(graph, labels, quota):
    return peel(graph, triangles(graph), labels, quota)


def tagged_core(graph, domain, labels, quota):
    """Direct core peeling, independent of the edge-state test."""
    return set().union(*peel([frozenset({v}) for v in domain],
                             [e for e in graph if e <= domain], labels, quota))


def walk_core(graph, domain, labels):
    """One quota of two. Retain exactly states with an infinite continuation."""
    nxt = {v: set() for v in domain}
    for e in graph:
        if e <= domain:
            a, b = e
            nxt[a].add(b)
            nxt[b].add(a)
    states = {(a, b) for a in domain for b in nxt[a]}
    while True:
        keep = {(a, b) for a, b in states
                if any((b, c) in states and labels[a][0] != labels[c][0] for c in nxt[b])}
        if keep == states:
            return {v for v in domain if len({labels[w][0] for w in nxt[v] if (v, w) in keep}) >= 2}
        states = keep


def edge(a, b):
    return frozenset((a, b))


def gates(inputs, quota):
    """An undirected bipartite graph. Each gate has two lists of alternatives.
    Return vertex tags, edges and gate identifiers. The first two quotas are >=2.
    """
    assert min(quota[:2]) >= 2 and len(quota) >= 2
    labels, graph = {}, set()

    def point(a, b):
        v = len(labels)
        labels[v] = (a, b) + (0,)*(len(quota)-2)
        return v

    def fill(v, missing):
        # Add permanently satisfied neighbours. Their first bank excludes
        # exactly the requested tags. Its opposite bank must see the whole
        # palette, so give the first bank a second private copy as well.
        width = max(quota)
        palette = [[x for x in range(k) if missing.get(i) != x] for i, k in enumerate(quota)]
        for j in range(width):
            y = len(labels)
            labels[y] = tuple(col[j % len(col)] for col in palette)
            graph.add(edge(y, v))
            left, right = [y], []
            for bank in (left, right):
                for t in range(width):
                    bank.append(len(labels))
                    labels[len(labels)] = tuple(t % k for k in quota)
            graph.update(edge(a, b) for a, b in product(left, right))

    g = [point(0, 0) for _ in inputs]
    for v, channels in zip(g, inputs):
        fill(v, {0: 1, 1: 1})
        for i, choices in enumerate(channels):
            for donor in choices:
                port, mid, tail = point(1-i, i), point(1, 1), point(0, 0)
                graph.update((edge(v, port), edge(port, mid), edge(mid, tail), edge(tail, g[donor])))
                fill(port, {i: 1})
                fill(mid, {i: 0})
                fill(tail, {1-i: 0})
    return labels, graph, g


def amplify(edges, groups, marks, hub, copies, sample):
    """Project onto a single coordinate, with a saturated second coordinate.
    'sample' lists (old vertex, second tag) pairs of extra peer copies.
    """
    immutable = set(marks) | {hub}
    assert set(v for v, _ in sample) <= set().union(*groups)-immutable
    labels, bucket = {}, {}
    for v in sorted(set().union(*edges)):
        bucket[v] = []
        for a in range(1 if v in immutable else copies):
            bucket[v].append(len(labels))
            labels[len(labels)] = (v, a)
    for v, a in sample:
        bucket[v].append(len(labels))
        labels[len(labels)] = (v, a)
    out = {edge(u, v) for i, j in edges for u, v in product(bucket[i], bucket[j])}
    return out, labels, bucket
