"""Recompute signed degrees, balanced triangles and cliques on the physical graph."""
from collections import defaultdict, deque
from itertools import permutations, product

from causes import PairIndex, Shared, alone, minimal
from check_caps import labels, triangle_motifs


def adjacency(edges):
    graph = defaultdict(set)
    for x, y in edges:
        graph[x].add(y)
        graph[y].add(x)
    return graph


def signed_core(adj, side):
    def good(x):
        pos = sum(side[x] == side[y] for y in adj[x])
        return pos >= 1 and len(adj[x])-pos >= 3

    queue = deque(x for x in adj if not good(x))
    while queue:
        x = queue.popleft()
        for y in adj.pop(x, ()):
            adj[y].remove(x)
            if not good(y):
                queue.append(y)
    return set(adj)


def clique(adj, k):
    # Independent branch and bound, no access to the assignment parts.
    def extend(vertices, need):
        if need == 0:
            return True
        while len(vertices) >= need:
            v = vertices.pop()
            if extend(vertices & adj[v], need-1):
                return True
        return False

    return extend({v for v in adj if len(adj[v]) >= k-1}, k)


def read(g, mask):
    edges = g.snapshot(mask)
    adj = adjacency(edges)
    big = clique(adj, g.k)
    core = g.core_port in signed_core(adj, g.side)
    triangles = list(triangle_motifs(edges))
    assert all(sum(g.side[x] != g.side[y] for x, y in t) in (0, 2) for t in triangles)
    truss = labels(edges, triangles)[g.truss_port] >= 3
    return core, truss, big


def dnf(m, terms):
    # Each input gate may be used in many terms.
    return [[[m+1+i for i in range(len(terms))]]] + [[] for _ in range(m)] + [
        [[j+1] for j in range(m) if (term >> j) & 1] for term in terms]


def run(m, c, t, variables, clauses):
    g = Shared(m, dnf(m, c), dnf(m, t), variables, clauses)
    assert all(g.side[a] != g.side[b] for a, b in g.switches)
    seen = set()
    for s in range(1 << m):
        def yes(terms):
            return any(s & i == i for i in terms)

        def ok(a):
            return all(any(bool(a >> (abs(v)-1) & 1) == (v > 0) for v in row) for row in clauses)

        expected = yes(c), yes(t), any(a & ((1 << m)-1) & ~s == 0 and ok(a)
                                      for a in range(1 << variables))
        got = read(g, s)
        assert got == expected, (s, got, expected)
        seen.add(got)
    return seen


def truth_tables():
    m, count, pairs = 4, 0, 0
    for v in product((False, True), repeat=1 << m):
        if not all(not v[s] or all(v[s | (1 << j)] for j in range(m))
                   for s in range(1 << m)):
            continue
        count += 1
        certs = minimal(v)
        width = max((s.bit_count() for s in certs), default=0)
        assert alone(v) == (width <= 1)
        for s in range(1 << m):
            assert v[s] == any(s & a == a for a in certs)
        if width <= 2:
            pairs += 1
            for order in permutations(range(m)):
                index = PairIndex(m, v.__getitem__)
                for i in order:
                    assert index.insert(i) == v[index.seen]
    assert count == 168
    print("PASS.", count, "monotone truth tables,", pairs*24, "pair-index histories.")


def main():
    truth_tables()
    assert run(0, [0], [], 0, []) == {(True, False, True)}
    assert len(run(3, [1], [2], 3, [[3]])) == 8
    run(4, [5, 10], [7, 12], 5, [[1, 2], [3, 5], [4, -5]])
    run(4, [3, 12, 7], [1, 6, 12], 5, [[1, -2], [2, 3], [3, -4], [4, 5], [-5, 1]])
    run(3, [], [0], 3, [[1], [-1]])
    print("PASS. 49 physical snapshots, including all eight answers on one shared star.")


if __name__ == '__main__':
    main()
