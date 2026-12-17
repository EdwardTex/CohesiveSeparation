"""Independently check the frozen construction by brute force on its first orders."""
from itertools import combinations
from math import prod
from check_caps import labels


def snapshot(n, edges):
    V = range(n)
    tri = [frozenset(combinations(t, 2)) for t in combinations(V, 3)]
    truss = labels(edges, [t for t in tri if t <= edges])
    core = labels(V, [frozenset(e) for e in edges])
    maxsets = set()
    for mask in range(1, 1 << n):
        S = {i for i in V if mask >> i & 1}
        if all(e in edges for e in combinations(sorted(S), 2)) and not any(
            all(tuple(sorted((u, v))) in edges for u in S) for v in set(V)-S
        ):
            maxsets.add(mask)
    return core, truss, maxsets


def run(n):
    q, r = divmod(n-3, 3)
    sizes = [3] + {0: [3]*q, 1: [4]+[3]*(q-1), 2: [3]*q+[2]}[r]
    part = [i for i, size in enumerate(sizes) for _ in range(size)]
    edges = {(u,v) for u,v in combinations(range(n), 2) if part[u] != part[v]}
    c, t, m = snapshot(n, edges)
    C, T, M = snapshot(n, edges | {(0,1), (1,2)})
    assert c == C and all(t[e] == T[e] for e in edges)
    assert len(m ^ M) == 5*prod(sizes[1:])
    print(n, len(m), len(M), len(m ^ M))


if __name__ == "__main__":
    for n in range(9, 15):
        run(n)
