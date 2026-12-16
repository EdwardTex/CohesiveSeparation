"""Check the two graph compilers and certify the finite range of the lower bound."""
from itertools import combinations, product
from collections import defaultdict
from math import comb

from check_caps import labels, triangle_motifs
from check_causes import adjacency, clique, dnf
from high_core import HighCore


def events(edges):
    """Peel events by their two endpoint counts, with the event itself included."""
    live = defaultdict(set)
    for e in edges:
        for v in e:
            live[v].add(e)
    out = {}
    while len(out) < len(edges):
        k = min(len(row) for row in live.values() if row)
        stack = [v for v, row in live.items() if len(row) == k]
        while stack:
            v = stack.pop()
            while live[v]:
                e = live[v].pop()
                out[e] = k
                w = e[1] if v == e[0] else e[0]
                live[w].remove(e)
                if len(live[w]) == k:
                    stack.append(w)
    return out


def enabled(index, mask):
    return {key for i, key in enumerate(index) if mask >> i & 1}


def physical(m, c, t, n, clauses, share):
    host = HighCore(m, dnf(m, c), dnf(m, t), n, clauses, share)
    assert set(host.keys) & set(host.core_keys) == set(host.keys[:share])
    if share == 1:
        assert all(host.x in key for key in host.keys+host.core_keys)

    def truth(mask, terms):
        return any(mask & i == i for i in terms)

    def sat(a):
        return all(any(bool(a >> (abs(v)-1) & 1) == (v > 0) for v in row) for row in clauses)

    seen = set()
    for mask in range(1 << m):
        edges = host.snapshot(mask)
        assert edges-host.base == enabled(host.keys, mask) | enabled(host.core_keys, mask)
        adj = adjacency(edges)
        cores = labels(adj, (set(e) for e in edges))
        trusses = labels(edges, triangle_motifs(edges))
        stamps = events(edges)
        assert all(stamps[e] == min(cores[e[0]], cores[e[1]]) for e in edges)
        if not mask:
            c0, t0, s0 = cores, trusses, stamps
        C, T = truth(mask, c), truth(mask, t)
        Q = any(sat(a) and not (a & ((1 << m)-1) & ~mask) for a in range(1 << n))
        assert cores[host.core_port] == host.level-1+C
        assert trusses[host.truss_port] == 2+T
        assert clique(adj, host.k) == Q
        for old, new, rank, bit in ((c0, cores, host.level, C),
                                    (s0, stamps, host.level, C), (t0, trusses, 3, T)):
            delta = {(old[v], new[v]) for v in old if old[v] != new[v]}
            assert delta == ({(rank-1, rank)} if bit else set())
        assert all(trusses[e] == host.d for e in edges-host.base if e in host.keys)
        assert all(trusses[e] == 0 for e in edges-host.base if e not in host.keys)
        seen.add((C, T, Q))
    print(f'PASS. Switch count {2*m-share}, {len(c0)} vertices, {1 << m} snapshots.')
    return seen


def controls():
    count = 0
    for a, b, p, q, r, s in product((0, 1), repeat=6):
        if p <= min(q, r) and max(q, r) <= s:
            actual = s and 1+a+b+max(q, r)+p >= 3 and 2+a+q >= 3 and 2+b+r >= 3
            assert bool(actual) == bool((p, q, r, s)[2*a+b])
            count += 1
    print(f'PASS. {count} monotone cofactor tests.')


def certify(n, marks):
    # Clauses are exactly triples whose sum mod n is a mark.
    pairs = list(combinations(range(n), 2))
    third = {ij: [] for ij in pairs}
    rest = [[] for _ in range(n)]
    for t in combinations(range(n), 3):
        if sum(t) % n in marks:
            for ij in combinations(t, 2):
                third[ij].append(sum(t)-sum(ij))
            for i in t:
                rest[i].append(tuple(x for x in t if x != i))

    def negative(t):
        # t has four distinct elements. Check all four triples.
        total = sum(t)
        return all((total-x) % n not in marks for x in t)

    def witness(i, j, h):
        for a in third[min(i, h), max(i, h)]:
            if a == j:
                continue
            for b in third[min(i, j), max(i, j)]:
                if b in (a, h) or not negative((j, h, a, b)):
                    continue
                for c, d in rest[j]:
                    used = (i, h, a, b)
                    if c not in used and d not in used and negative((c, d, i, b)) and negative((c, d, h, a)):
                        return True
        return False

    def oriented(i, j, h):
        return witness(i, j, h) or witness(j, i, h)

    for i, j in pairs:
        assert any(oriented(i, j, h) for h in range(n) if h not in (i, j)), (n, i, j)
    for i, j, h in combinations(range(n), 3):
        assert oriented(i, j, h) or oriented(i, h, j) or oriented(j, h, i), (n, i, j, h)
    return len(pairs), comb(n, 3)


def finite():
    marks = [0, 1, 4, 9, 15, 22, 32, 34]
    assert len({j-i for i, j in combinations(marks, 2)}) == 28
    totals = [certify(n, set(marks[:3 if n == 14 else 4])) for n in range(14, 69)]
    print('PASS. Sizes 14..68, pair and triple counts:', tuple(map(sum, zip(*totals))))


if __name__ == '__main__':
    controls()
    finite()
    for shared in (1, 2):
        assert len(physical(3, [1], [2], 3, [[3]], shared)) == 8
        physical(2, [3], [1, 2], 2, [[1], [-2]], shared)
        physical(3, [4, 3], [5], 3, [[1, 2], [3, -1]], shared)
    physical(1, [1], [], 1, [[1], [-1]], 1)
