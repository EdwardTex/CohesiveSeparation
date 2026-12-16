"""Independent checks by truss peeling and maximal clique enumeration."""
from functools import lru_cache
from itertools import combinations, count, product

from check_caps import labels, triangle_motifs
from check_clones import adj, maximal, mirror, undirected
from frozen_flag import BalancedFlag, FrozenFlag


def levels(E):
    return labels(E, triangle_motifs(E))


def replay(V, E, steps):
    E = set(E)
    index = FrozenFlag(V, E)
    answers = []
    for x, r, z in steps:
        before, old = maximal(E, V), levels(E)
        edge = tuple(sorted((x, z)))
        assert edge not in E and len({x, r, z}) == 3
        E.add(edge)
        N = adj(mirror(E))
        assert N[x] == N[r] and old.items() <= levels(E).items()
        entry = index.table[index.rep[r], index.rep[z]]
        after = maximal(E, V)
        D, L = len(after-before), len(before-after)
        assert index.advance(x, r, z) == (D > 1)
        if entry is not None and D > 1:
            assert D == L
        answers.append((D, L))
    return answers


def histories(n):
    V = set(range(n))
    pairs = list(combinations(sorted(V), 2))

    @lru_cache(None)
    def peel(E):
        return levels(E)

    def visit(E, suffix):
        N = adj(mirror(set(E)))
        for x in sorted(V):
            for r in V - {x}:
                if N[r] != N[x]:
                    continue
                for z in N[x]:
                    F = E - {tuple(sorted((x, z)))}
                    if peel(F).items() <= peel(E).items():
                        steps = [(x, r, z)] + suffix
                        replay(V, F, steps)
                        yield len(steps)
                        yield from visit(F, steps)

    return [depth for mask in range(1 << len(pairs))
            for depth in visit(frozenset(e for i, e in enumerate(pairs)
                                          if mask >> i & 1), [])]


def signed_levels(signs):
    return labels(signs, (m for m in triangle_motifs(signs)
                          if sum(signs[e] for e in m) % 2 == 0))


def signed_replay(V, signs, steps):
    table = BalancedFlag(V, signs)
    signs = dict(signs)
    for x, r, z, sign in steps:
        old = signed_levels(signs)
        signs[tuple(sorted((x, z)))] = sign
        assert old.items() <= signed_levels(signs).items()
        # Orient each possible extension relative to x, check all chords directly.
        def bit(a, b):
            return signs.get(tuple(sorted((a, b))))
        assert all(bit(x, a) == bit(r, a) for a in V)
        points = {a for a in V if bit(x, a) is not None
                  and bit(a, z) == bit(x, a) ^ sign}
        pairs = {(a, b) for a, b in combinations(sorted(points), 2)
                 if bit(a, b) == bit(x, a) ^ bit(x, b)}
        assert table.advance(x, r, z, sign) == (len(maximal(pairs, points)) > 1)


def signed():
    V = set(range(4))
    pairs = list(combinations(range(4), 2))

    def visit(E, suffix):
        rows = {x: {a: s for e, s in E.items() if x in e for a in e if a != x}
                for x in V}
        for x, r in product(V, repeat=2):
            if x != r and rows[x] == rows[r]:
                for z, sign in rows[x].items():
                    F = E.copy()
                    del F[tuple(sorted((x, z)))]
                    if signed_levels(F).items() <= signed_levels(E).items():
                        steps = [(x, r, z, sign)] + suffix
                        signed_replay(V, F, steps)
                        yield 1
                        yield from visit(F, steps)

    return sum(sum(visit({e: s for e, s in zip(pairs, bits) if s is not None}, []))
               for bits in product((None, 0, 1), repeat=len(pairs)))



def split():
    # Two copies of each of u and d, one auxiliary vertex, extra universal points.
    for n in range(7, 17):
        V = set(range(n))
        E = set(combinations(range(n), 2)) - {
            (0, 3), (2, 4), (1, 5), (5, 6), (1, 3), (1, 4)}
        index = FrozenFlag(V, E)
        early, pair = index.table[0, 1]
        assert 3 not in early and set(pair) == {2, 6}
        assert replay(V, E, [(4, 2, 1), (3, 0, 1)]) == [(1, 1), (2, 2)]
        phase = {0, 2, 3, 4}
        signed_replay(V, {e: int((e[0] in phase) != (e[1] in phase)) for e in E},
                      [(4, 2, 1, 1), (3, 0, 1, 1)])
        # Move the first missing edge to the u side. The old point 4
        # now witnesses overflow directly at the last insertion.
        E.add((1, 4))
        E.remove((0, 4))
        for ends in ([1, 2, 4], [0, 3, 5], [2, 4, 5]):
            extra = list(range(len(V), len(V)+n-5))
            V.update(extra)
            E.update(product(ends, extra))
            E.update(combinations(extra, 2))
        assert 3 in FrozenFlag(V, E).table[0, 1][0]
        assert replay(V, E, [(4, 2, 0), (3, 0, 1)])[-1] == (2, 2)


def more_splits():
    # The type graph has one nonempty type and no crossing.
    V = set(range(9))
    E = (set(combinations(range(9), 2)) - {(0, 3), (2, 4), (1, 3), (1, 4)}
         - undirected(product([5, 8], [1, 6, 7])))
    early, pair = FrozenFlag(V, E).table[0, 1]
    assert 3 not in early and pair == (2,)
    assert replay(V, E, [(4, 2, 1), (3, 0, 1)])[-1] == (2, 2)
    # K_{2,b,2} plus v. Bipartite blocks keep every core number fixed.
    for b in (2, 3, 5, 10):
        U, D, J, v = [0, 3], [2, 4] + list(range(7, b+5)), [5, 6], 1
        E = undirected(e for A, B in combinations([U, D, J], 2) for e in product(A, B))
        E.update({(0, v), (v, 2), (v, 6)})
        K = b + 6
        ids = count(b+5)
        for A in (U, D, J, [v]):
            left = A + [next(ids) for _ in range(K-len(A))]
            right = [next(ids) for _ in range(K)]
            E.update(product(left, right))
        V = set(range(next(ids)))
        steps = [(i, 2, v) for i in D[1:]] + [(3, 0, v)]
        assert replay(V, E, steps) == [(1, 1)]*(b-1) + [(b, b)]
        for step in [None] + steps:
            if step:
                E.add(tuple(sorted((v, step[0]))))
            N = adj(mirror(E))
            assert min(map(len, N.values())) == K
            assert {a for a in N if len(N[a]) > K} == set(range(b+5))



def reduction(n, matrix, q):
    ids = count()
    def fresh(size):
        return [next(ids) for _ in range(size)]
    h = next(ids)
    k = n + q + 1
    R, C, T, W, Z = fresh(n), fresh(n), fresh(q), fresh(k), fresh(k)
    B, D = R + T + Z, C + W
    L = max(len(B), len(D)) + 1
    P = fresh(L)
    E = {(R[i], C[j]) for i, j in matrix}
    E.update(product(T, C))
    E.update(product(B, W))
    E.update(product([h], T + Z + W))
    def block(A, B, C):
        for a, b in combinations([A, B, C], 2):
            E.update(product(a, b))
    block(P, B + fresh(L-len(B)), fresh(L))
    block(P, fresh(L), D + fresh(L-len(D)))
    block([h] + fresh(L-1), fresh(L), fresh(L))
    return h, R, C, B + D, k, L, undirected(E)


def lower():
    n = 2
    subsets = [s for i in range(n+1) for s in combinations(range(n), i)]
    for q in (1, 2):
        for bits in range(16):
            M = {(i, j) for i, j in product(range(n), repeat=2)
                 if bits >> (n*i+j) & 1}
            h, R, C, base, k, L, E = reduction(n, M, q)
            # All row subsets and all column subsets, including intermediate states.
            for rows, cols in product(subsets, repeat=2):
                F = E | {(h, R[i]) for i in rows} | {(h, C[j]) for j in cols}
                N = adj(mirror(F))
                assert min(map(len, N.values())) == 2*L
                core = set(N)
                while core:
                    low = {v for v in core if len(N[v] & core) <= 2*L}
                    assert low
                    core -= low
                for (x, y), value in levels(F).items():
                    expected = L
                    if x == h and y in base:
                        expected = k
                        if y in C:
                            j = C.index(y)
                            expected = q + sum((i, j) in M for i in rows)
                            assert len(N[h] & N[y]) == expected
                    assert value == expected > 0


if __name__ == '__main__':
    depths = histories(5)
    print(len(depths), 'marked histories, max length', max(depths))
    print(signed(), "signed histories")
    split()
    more_splits()
    lower()
    print('PASS split examples and 512 tripartite states')
