"""Physical checks for the higher-order uniqueness test and common peeling orders."""
from itertools import combinations, count, product
from math import comb

from check_caps import labels
from check_clones import adj, maximal, mirror, undirected
from check_frozen_flag import reduction
from check_link_index import column_host
from frozen_flag import FrozenFlag, square_gain


def clique_motifs(V, E, k):
    for C in combinations(sorted(V), k+2):
        W = set(combinations(C, 2))
        if W <= E:
            yield W


def patterns():
    for m in range(3, 12):
        V = set(range(m+6))
        E = set(combinations(sorted(V), 2)) - {
            (0, 1), (2, 3), (4, 7), (5, 7), (4, 8), (6, 8)}
        N = adj(mirror(E))
        for k in range(1, m+2):
            def choose(t):
                return comb(m-3, t) if t >= 0 else 0
            expected = choose(k) + 4*choose(k-1) + 4*choose(k-2)
            support = {e: sum(set(combinations(C, 2)) <= E
                              for C in combinations(sorted(N[e[0]] & N[e[1]]), k))
                       for e in E}
            assert min(support.values()) == support[7, 8] == expected
            assert square_gain(m, k) == (expected > comb(m, k))


def history(V, E, steps, k):
    index = FrozenFlag(V, E, order=k)
    N = adj(mirror(E))
    for x, r, z in steps:
        key = index.rep[r], index.rep[z]
        entry = index.table[key]
        if entry is not None:
            assert len(entry[1]) <= 2*k
        edge = tuple(sorted((x, z)))
        assert edge not in E
        E = E | {edge}
        N[x].add(z)
        N[z].add(x)
        assert N[x] == N[r]
        assert index.advance(x, r, z) == (len(maximal(E, N[x] & N[z])) > 1)


def small():
    # Enumerate every two-step history on five vertices for K4 support.
    V = set(range(5))
    pairs = list(combinations(range(5), 2))
    levels = {}
    edits = {}
    total = 0
    for mask in range(1 << len(pairs)):
        E = frozenset(e for i, e in enumerate(pairs) if mask >> i & 1)
        levels[E] = labels(E, clique_motifs(V, E, 2))
        N = adj(mirror(set(E)))
        edits[E] = []
        for x, r in product(V, repeat=2):
            if x != r and N[x] == N[r]:
                for z in N[x]:
                    F = E - {tuple(sorted((x, z)))}
                    if levels[F].items() <= levels[E].items():
                        edits[E].append((F, (x, r, z)))
                        for G, step in edits[F]:
                            history(V, G, [step, (x, r, z)], 2)
                            total += 1
    return total


def separate():
    # The k-th order remains fixed while all smaller orders rise at 0v.
    for k, width in product(range(2, 5), (3, 5)):
        U = list(range(3))
        D = list(range(3, 3+width))
        J = list(range(3+width, 6+width))
        v = 6+width
        V = set(range(v+1+2*k-3))
        E = set(combinations(sorted(V), 2))
        for group in (U, D, J):
            E -= set(combinations(group, 2))
            E -= {(a, v) for a in group[1:]}
        steps = [(a, group[0], v) for group in (D, U) for a in group[1:]]
        idx = FrozenFlag(V, E, order=k)
        early, pair = idx.table[0, v]
        assert set(pair) == {D[0], J[0]} and U[-1] not in early
        history(V, E, steps, k)
        G = E.copy()
        for t in range(len(steps)+1):
            assert set(labels(G, clique_motifs(V, G, k)).values()) == {comb(2*k-1, k)}
            if t < len(steps):
                G.add((steps[t][0], v))
        for i in range(1, k):
            old = labels(E, clique_motifs(V, E, i))
            new = labels(G, clique_motifs(V, G, i))
            assert old[0, v] == comb(2*k-1, i) < new[0, v]
        N = adj(mirror(G))
        assert len(maximal(G, N[U[-1]] & N[v])) == width


def growing():
    # An incomplete candidate list can miss the only hit if the order is large.
    n = 6
    E, h, groups, _ = column_host(n, set(product(range(n), repeat=2)), 1)
    V = set(range(2+4*n))
    k = n+3
    assert max(map(len, maximal(E | {(h, b) for a, b in groups}, V))) < k+2
    idx = FrozenFlag(V, E, order=k)
    assert len(idx.table[groups[n][0], h][1]) == n
    for mask in range(1 << n):
        chosen = [g for i, g in enumerate(groups[:n]) if mask >> i & 1]
        history(V, E, [(b, a, h) for a, b in chosen + groups[n:]], k)


def reserve(E, ids, public, d, b):
    # Two cliques, each with a public part and a private tail.
    H = 2*b*d
    front, back = [], []
    for _ in range(2):
        C = [next(ids) for _ in range(H+1)]
        E.update(combinations(C, 2))
        E.update(product(C[:H-d], public))
        front.extend(C[:H-d])
        back.extend(C[H-d:])
    return H, set(front), set(back)


def row_host(n, M, q, b):
    ids = count()
    h, spare = next(ids), next(ids)
    R, C = [[(next(ids), next(ids)) for _ in range(n)] for _ in range(2)]
    E = {e for A, B in combinations(R, 2) for e in product(A, B)}
    for i, j in M:
        E.update(product(R[i], C[j]))
    row, col = set(sum(R, ())), set(sum(C, ()))
    J = {next(ids) for _ in range(q-2)}
    H, front, back = reserve(E, ids, row | J, 4*n+q, b)
    F = {next(ids) for _ in range(H)}
    E.update(combinations(F, 2))
    E.update(product(F | J, col))
    E.update(product([h], front | back | J | F | {g[0] for g in R+C}))
    E.update(product([spare], front | back | J | F | row | col))
    return undirected(E), h, R+C, H, [back, front, row | J, col, F]


def profile(N, X, b):
    # Compute counts up to triples in a neighbourhood, including all mixed cliques.
    assert b <= 3
    out = [len(X)]
    if b >= 2:
        out.append(sum(len(N[v] & X) for v in X)//2)
    if b >= 3:
        if out[1] == comb(len(X), 2):
            out.append(comb(len(X), 3))
        else:
            # Each triangle i < j < k is charged once to ij.
            later = {v: [w for w in N[v] & X if w > v] for v in X}
            mask = {v: sum(1 << w for w in later[v]) for v in X}
            out.append(sum((mask[v] & mask[w]).bit_count() for v in X for w in later[v]))
    return out


def certificate(N, domain, H, order, b):
    # A coordinatewise sandwich certifies every increasing test simultaneously.
    def dominates(A, B):
        return all(a >= b for a, b in zip(A, B))
    target = [comb(H, k) for k in range(1, b+1)]
    for v in domain:
        assert dominates(profile(N, N[v] & domain, b), target)
    live = set(domain)
    for block in order:
        for v in live & block:
            assert dominates(target, profile(N, N[v] & live, b))
        live -= block
    assert not live


def count_maximal(N, todo, seen):
    # Pivoting avoids visiting all subsets of the large auxiliary clique.
    if not todo:
        return int(not seen)
    pivot = max(todo | seen, key=lambda v: len(todo & N[v]))
    total = 0
    for v in todo - N[pivot]:
        total += count_maximal(N, todo & N[v], seen & N[v])
        todo.remove(v)
        seen.add(v)
    return total


def lower():
    M = {(0, 0), (1, 0), (1, 1)}
    states = 0
    for q, b in product((2, 3), (2, 3)):
        E, h, groups, H, order = row_host(2, M, q, b)
        for mask in range(16):
            G = E | {(h, y) for i, (x, y) in enumerate(groups) if mask >> i & 1}
            N = adj(mirror(G))
            certificate(N, N[h], H, order, b)
            for i, (x, y) in enumerate(groups):
                if mask >> i & 1:
                    assert N[x] == N[y]
                    if i >= 2:
                        a = sum(mask >> j & 1 for j, l in M if l == i-2)
                        assert count_maximal(N, N[h] & N[y], set()) == q-1 + 2**a
            states += 1
    # Physical outer layer on a small arbitrary mutable centre and static exterior.
    for mask in range(8):
        h, U = 0, {1, 2, 3}
        E = {(1, 2), (2, 3)} | {(0, i+1) for i in range(3) if mask >> i & 1}
        ids = count(4)
        H, front, back = reserve(E, ids, U, 4, 3)
        private = {next(ids) for _ in range(H)}
        E.update(combinations([h] + sorted(private), 2))
        N = adj(mirror(undirected(E)))
        certificate(N, set(N), H, [back | private, front, U | {h}], 3)
    # The no-peer tripartite construction also freezes joint vertex tests.
    h, R, C, base, k, L, E = reduction(2, M, 1)
    for mask in range(16):
        G = E | {(h, y) for i, y in enumerate(R+C) if mask >> i & 1}
        N = adj(mirror(G))
        V = set(N)
        assert all(len(N[v]) >= 2*L and profile(N, N[v], 2)[1] >= L*L for v in V)
        while V:
            peel = {v for v in V if len(N[v] & V) <= 2*L
                    and profile(N, N[v] & V, 2)[1] <= L*L}
            assert peel
            V -= peel
    return states


if __name__ == '__main__':
    patterns()
    print('PASS cross-pattern support counts, m = 3 through 11')
    print('PASS', small(), 'two-step histories with frozen K4 support')
    separate()
    print("PASS six strict separations from all lower orders")
    growing()
    print('PASS growing-order matrix and', lower(), 'mixed spoke states')
