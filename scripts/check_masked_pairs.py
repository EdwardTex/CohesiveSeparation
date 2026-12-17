"""Power-set oracles for the two-snapshot theorem and residual exposure."""
from itertools import product
from random import Random

from check_delta import subsets
from check_fiber_rank import maxima
from edit_overlap import local_tables
from masked_pairs import encode, frozen, joint, masks, minimal, parameters, visible


def avoids(H, x):
    return all(not e <= x for e in H)


def compare(V, r, old, new):
    P, Q = [maxima(V, lambda s: avoids(H, s)) for H in (old, new)]
    expected = {('-', s) for s in P-Q} | {('+', s) for s in Q-P}
    got = list(joint(V, r, old, new))
    assert set(got) == expected and len(got) == len(expected)
    direct = {('-', s) for s in P if not avoids(new, s)}
    direct |= {('+', s) for s in Q if not avoids(old, s)}
    assert set(got[:len(direct)]) == direct


def check_cover(V, r, old, new):
    P, Q = [minimal(V, r, H) for H in (old, new)]
    B = masks(V, P, Q)
    hits = 0
    for A in subsets(V):
        if not avoids(Q, A):
            continue
        H = {e for e in P if e <= A}
        assert H <= visible(P, Q)
        if not H:
            continue
        for a, table in local_tables(A, H):
            assert table == maxima(a, lambda s: avoids(H, s))
        for J in subsets(V-A):
            if not avoids(Q, J):
                continue
            W = frozenset().union(*(e for z in J for e in B[z]))
            R = {f & A for f in Q if f <= A | J}
            for E in R:
                assert 0 < len(E) < r
                for e in H:
                    if e <= E:
                        hits += 1
                        assert e <= W
                        assert all(not E & W <= x for x in table)
    return hits


def formula(n, clauses):
    V, old, new, X = encode(n, clauses)
    d, b = parameters(V, 3, old, new)
    assert d == 1
    assert b == (n if clauses else 0)
    assert all(len(e) == 3 for e in new)
    expected = {('+', X)}
    for assignment in product((False, True), repeat=n):
        if all(any(assignment[abs(i)-1] == (i > 0) for i in c) for c in clauses):
            expected.add(('-', frozenset(2*i+v for i, v in enumerate(assignment))))
    got = list(joint(V, 3, old, new))
    assert len(got) == len(expected) and set(got) == expected


def check_layers(n, clauses):
    from check_caps import labels, triangle_motifs
    from check_online import maximal_cliques

    V, old, edits, bans, X = frozen(n, clauses)
    assert (V, old, edits) == frozen(n, [[] for _ in clauses])[:3]
    width = 2*n + len(clauses)
    start = None
    for i in range(n+1):
        edges = old | set(edits[:i])
        core = labels(V, map(set, edges))
        assert set(core.values()) == {width+1}
        motifs = list(triangle_motifs(edges))
        for triangles in (motifs, [m for m in motifs if frozenset().union(*m) not in bans]):
            support = labels(edges, triangles)
            assert all(support[e] == width for e in old)
        if i not in (0, n):
            continue
        rows = set()
        for c in maximal_cliques(V, edges):
            if avoids(bans, c):
                rows.add(c)
            else:
                rows.update(maxima(c, lambda a: avoids(bans, a)))
        result = {s for s in rows if not any(s < t for t in rows)}
        if i == 0:
            start = result
        else:
            assert result-start == {X}
            assert start-result == {frozenset(2*j+v for j, v in enumerate(a))
                                    for a in product((False, True), repeat=n)
                                    if all(any(a[abs(x)-1] == (x > 0) for x in c)
                                           for c in clauses)}


if __name__ == '__main__':
    V = frozenset(range(3))
    families = list(subsets([e for e in subsets(V) if len(e) >= 2]))
    pairs = hits = cnfs = 0
    for P, Q in product(families, repeat=2):
        compare(V, 3, P, Q)
        hits += check_cover(V, 3, P, Q)
        pairs += 1
    rng = Random(411)
    for n in range(4, 8):
        V = frozenset(range(n))
        for _ in range(48):
            r = rng.randint(3, min(n, 5))
            edges = [e for e in subsets(V) if 2 <= len(e) <= r]
            P, Q = [{e for e in edges if rng.random() < 0.13} for _ in range(2)]
            compare(V, r, P, Q)
            hits += check_cover(V, r, P, Q)
            pairs += 1
    assert hits > 0
    for n in range(2, 7):
        for clauses in ([], [[]], [[1, -1]], [[1], [-1]], [[-n]]):
            formula(n, clauses)
            cnfs += 1
        for _ in range(24):
            clauses = [[rng.choice((-1, 1))*rng.randint(1, n)
                        for _ in range(rng.randrange(5))] for _ in range(rng.randrange(6))]
            formula(n, clauses)
            cnfs += 1
    print(f'PASS. {pairs} pairs, {hits} covered incidences, {cnfs} CNFs.')
    for n in (3, 4):
        for clauses in ([], [[]], [[1], [-1]], [[-1, 2], [3]]):
            check_layers(n, clauses)
    print('PASS. 8 frozen hosts, 36 intermediate and endpoint snapshots.')
