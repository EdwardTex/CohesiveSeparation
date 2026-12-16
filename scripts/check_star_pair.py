"""Recompute both full tables and clique existence on the physical host."""
from itertools import combinations

from check_caps import labels, triangle_motifs
from check_causes import adjacency, clique, dnf
from star_pair import PairQuery, StarPair


def snapshot(host, a, b):
    edges = host.snapshot(a, b)
    adj = adjacency(edges)
    core = labels(adj, (set(e) for e in edges))
    truss = labels(edges, triangle_motifs(edges))
    assert all(truss[e] == 0 for e in set(host.core_keys) & edges)
    assert all(truss[e] == host.d for e in set(host.keys) & edges)
    big = clique(adj, host.k)
    return core, truss, big


def check(m, c, t, n, clauses, split=False):
    host = StarPair(m, dnf(m, c), dnf(m, t), n, clauses)
    c0, t0, _ = snapshot(host, 0, 0)
    assert c0[host.core_port] == t0[host.truss_port] == 2
    masks = range(1 << m)
    seen, count = set(), 0
    for b in masks:
        def sat(z):
            return all(any(bool(z >> (abs(v)-1) & 1) == (v > 0) for v in row) for row in clauses)

        f = any(z & ((1 << m)-1) & ~b == 0 and sat(z) for z in range(1 << n))
        for a in (masks if split else [b]):
            C = any(a & i == i for i in c)
            T = any(b & i == i for i in t)
            core, truss, big = snapshot(host, a, b)
            assert (core[host.core_port], truss[host.truss_port], big) == (2+C, 2+T, f)
            for table, old, bit in ((core, c0, C), (truss, t0, T)):
                delta = {(old[v], table[v]) for v in old if table[v] != old[v]}
                assert delta == ({(2, 3)} if bit else set()), (a, b, bit, delta)
            count += 1
            if a == b:
                seen.add((C, T, big))
    print(f'PASS. {count} states, {len(c0)} vertices, {len(t0)} permanent edges.')
    return seen


def obstruction():
    # Every missing pair of a 5-clique, with all 2^5 attachments of a sixth vertex.
    pairs = set(combinations(range(5), 2))
    count = 0
    for e in pairs:
        for mask in range(32):
            g = pairs | {(i, 5) for i in range(5) if mask >> i & 1}
            def members(edges):
                table = labels(range(6), (set(p) for p in edges))
                return {v for v, k in table.items() if k >= 3}
            assert members(g) == members(g-{e})
            count += 1
    print(f'PASS. {count} edge completions.')


def pair_query():
    # Every physical prefix freezes both full tables, including old switches.
    c = dnf(3, [])
    g = PairQuery(3, c, c, 1, [(0, 1), (0, 2)])
    old, prior, _ = snapshot(g, 0, 0)
    for b in range(8):
        new, current, big = snapshot(g, 0, b)
        assert old == new and all(current[e] == t for e, t in prior.items())
        assert big == bool(b & 1 and b & 6)
    print('PASS. Fixed target 5, one star, eight fully frozen subsets.')


def single_table():
    off = dnf(3, [])
    matrix = dnf(3, [3, 5])
    for choose_core in (False, True):
        c, t = (matrix, off) if choose_core else (off, matrix)
        g = PairQuery(3, c, t, 1, [])
        old, prior, _ = snapshot(g, 0, 0)
        for s in range(8):
            a, b = (s, 0) if choose_core else (0, s)
            new, current, big = snapshot(g, a, b)
            yes = bool(s & 1 and s & 6)
            assert not big
            assert (old != new) == (choose_core and yes)
            assert any(current[e] != k for e, k in prior.items()) == (not choose_core and yes)
            assert (new[g.core_port] == 3) == (choose_core and yes)
            assert (current[g.truss_port] == 3) == (not choose_core and yes)
    print('PASS. Either table alone reports a matrix pair on 16 subsets.')


def quantified():
    # Two existential bits, two universal bits. A bit in bad indicates
    # that a particular assignment has some counterexample.
    inside = [{2*i+((a >> i) & 1) for i in range(2)} for a in range(4)]
    for bad in range(16):
        found = False
        for mask in range(16):
            s = {j for j in range(4) if mask >> j & 1}
            full = all({2*i, 2*i+1} & s for i in range(2))
            q = any(bad >> a & 1 and z <= s for a, z in enumerate(inside))
            found |= full and not q
        assert found == (bad != 15)
    print('PASS. All 16 sets of existential assignments with counterexamples.')


if __name__ == '__main__':
    quantified()
    pair_query()
    single_table()
    obstruction()
    assert len(check(3, [1], [2], 3, [[3]])) == 8
    check(2, [3], [1, 2], 2, [[1, 2]], split=True)
    check(2, [1, 2], [3], 3, [[1, -3], [2, 3]])
    check(1, [], [], 1, [[1], [-1]])
