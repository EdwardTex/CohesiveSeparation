"""All layers of both peels and maximal cliques in the same lift."""
from itertools import combinations, product
from check_caps import labels, triangle_motifs


def pairs(L, R):
    return {tuple(sorted(e)) for e in product(L, R)}


def scaffold(n):
    A = set(range(n))
    B, C, W = [set(range(i, i+n)) for i in (n, 7*n, 13*n)]
    x = min(W)
    H = pairs(A, B | C | {x}) | pairs(B, C)
    for start in (n, 7*n, 13*n):
        H |= pairs(range(start, start+3*n), range(start+3*n, start+6*n))
    assert len(H) == 30*n*n+n
    return H, A, B, C, x


def maximal(V, E):
    adj = {x: set() for x in V}
    for a, b in E:
        adj[a].add(b)
        adj[b].add(a)

    def search(C, ext):
        if not ext:
            yield frozenset(C)
        for v in ext:
            if v > max(C, default=-1):
                yield from search(C | {v}, ext & adj[v])
    return set(search(set(), V))


def step(objects, motifs, k):
    degree = dict.fromkeys(objects, 0)
    for m in motifs:
        if m <= objects:
            for v in m:
                degree[v] += 1
    return {x for x in objects if degree[x] >= k}


def test(n):
    H, A, B, C, x = scaffold(n)
    V = set(range(19*n))
    edges = list(combinations(sorted(A), 2))
    aux = {e for e in H if not set(e) <= A | B | C | {x}}
    for mask in range(1 << len(edges)):
        G = {e for i, e in enumerate(edges) if mask >> i & 1}
        E = G | H
        motifs = list(triangle_motifs(E))
        raw, lifted = list(map(set, G)), list(map(set, E))
        c = labels(A, raw)
        u = labels(V, lifted)
        t = labels(E, motifs)
        assert all(u[v] == 2*n+1+c[v] and t[v, x] == c[v] for v in A)
        assert all(u[v] == 3*n for v in V-A)
        assert all(t[e] == (0 if e in aux else n) for e in E if x not in e or e in aux)
        cliques = maximal(A, G)
        expected = {q | {b, d} for q in cliques for b in B for d in C}
        expected.update(q | {x} for q in cliques)
        expected.update(frozenset(e) for e in aux)
        assert expected == maximal(V, E)
        # Include the initial round in which reservoir edges still exist.
        for k in range(1, n):
            S, T, U = A, E, V
            while True:
                W = step(S, raw, k)
                T = step(T, motifs, k)
                U = step(U, lifted, 2*n+1+k)
                assert T == (E-aux-{(v, x) for v in A-W})
                assert U == (V-A) | W
                if W == S:
                    break
                S = W
    print(n, 'vertices:', 1 << len(edges), 'snapshots,', len(H), 'permanent edges')


if __name__ == '__main__':
    for n in range(1, 5):
        test(n)
    print('PASS. Both full label tables, round projections and all maximal cliques.')
