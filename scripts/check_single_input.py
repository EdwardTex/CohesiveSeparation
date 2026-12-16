"""Recompute signed tables, temporal event levels and the large-clique bit."""
from collections import deque
from itertools import product

from check_caps import labels, triangle_motifs
from check_causes import adjacency, clique, dnf
from check_high_core import events
from single_input import Signed, SignedPairs, TwoDates, TwoDatePairs


def peel(adj, zero, a, b):
    counts = {u: [0, 0] for u in adj}
    for u in adj:
        for v in adj[u]:
            counts[u][(u in zero) != (v in zero)] += 1

    def bad(u):
        p, n = counts[u]
        return p < a or n < b

    todo = deque(u for u in adj if bad(u))
    while todo:
        u = todo.popleft()
        if u in counts:
            counts.pop(u)
            for v in adj[u]:
                if v in counts:
                    counts[v][(u in zero) != (v in zero)] -= 1
                    if bad(v):
                        todo.append(v)
    return set(counts)


def test(cls, m, c, t, *selector):
    g = cls(m, dnf(m, c), dnf(m, t), *selector)
    assert g.core_keys == g.keys and len(set(g.keys)) == m
    triples = set()
    for mask in range(1 << m):
        C, T = [any(s & mask == s for s in terms) for terms in (c, t)]
        if isinstance(g, (SignedPairs, TwoDatePairs)):
            Q = any(mask >> i & 1 and mask >> j & 1 for i, j in g.pairs)
        else:
            n, clauses = selector
            Q = any(not (w & ((1 << m)-1) & ~mask) and all(
                any(bool(w >> (abs(v)-1) & 1) == (v > 0) for v in clause)
                for clause in clauses) for w in range(1 << n))
        edges = g.snapshot(mask)
        adj = adjacency(edges)
        tri = list(triangle_motifs(edges))
        truss = labels(edges, tri)
        assert clique(adj, g.k) == Q
        if not mask:
            t0 = truss
        changes = {(old, truss[e]) for e, old in t0.items() if old != truss[e]}
        assert changes == ({(2, 3)} if T else set())
        assert truss[g.truss_port] == 2+T
        assert all(truss[e] == g.d for e in edges-g.base)
        if isinstance(g, Signed):
            assert all(len(adj[u] & g.zero) <= 3 for u in g.cols)
            assert len(adj[g.x] & g.zero) == 3
            assert all(sum((u in g.zero) != (v in g.zero) for u, v in triangle) % 2 == 0
                       for triangle in tri)
            now = {(a, b): peel(adj, g.zero, a, b)
                   for a, b in product(range(1, 5), repeat=2)}
            if not mask:
                s0 = now
            assert {p for p in now if s0[p] != now[p]} == (
                {(1, 3), (2, 3), (3, 3)} if C else set())
            assert (g.core_port in now[1, 3]) == C
        else:
            dates = g.stamp(mask)
            early = {e for e in edges if dates[e] == 0}
            late = edges-early
            assert late == g.base-g.early
            assert all(triangle & early <= set(g.keys) for triangle in tri)
            # Radius zero uses two disjoint inventories. Radius one and
            # every larger radius use the full tables computed above.
            zero = events(early)
            both = events(edges)
            if not mask:
                e0, all0 = zero, both
                late_truss = labels(late, triangle_motifs(late))
            assert all(both[e] == k for e, k in all0.items())
            assert all(both[e] == 2*g.d for e in early)
            assert late_truss == labels(late, triangle_motifs(late))
            assert not list(triangle_motifs(early))
            assert {(v, zero[e]) for e, v in e0.items() if zero[e] != v} == (
                {(2, 3)} if C else set())
            assert all(zero[e] == 2+C for e in early if g.core_port in e)
        triples.add((C, T, Q))
    print(f'PASS. {cls.__name__}, {1 << m} states, {len(g.base)} initial edges.')
    return triples


if __name__ == '__main__':
    for host in (Signed, TwoDates):
        assert len(test(host, 3, [1], [2], 3, [[3]])) == 8
    for host in (SignedPairs, TwoDatePairs):
        test(host, 3, [3, 4], [5], 1, [(0, 1), (0, 2)])
