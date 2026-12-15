"""Compare enumerators to powerset differences and physical frozen hosts."""
from itertools import combinations, product, permutations
from check_caps import labels, triangle_motifs
from check_online import maximal_cliques
from enumerate_delta import (pairs, signed, tournament, prefix, triples,
                             delta, biclique_losses)


def subsets(v):
    for k in range(len(v) + 1):
        yield from map(frozenset, combinations(v, k))


def oracle(v, valid):
    feasible = [s for s in subsets(v) if valid(s)]
    return {s for s in feasible if not any(s < t for t in feasible)}


def check(stream, expected):
    out = list(stream)
    assert len(out) == len(expected) and set(out) == expected, (out, expected)


def instance(v, model, valid, edits, hyper=False):
    if hyper:
        ok, generate = model
    else:
        ok, local = model

        def generate(vertices, required):
            return prefix(vertices, ok, local, required)

    post = oracle(v, valid)
    check(generate(v, frozenset()), post)
    for e in edits:
        old = oracle(v, lambda s: not e <= s and valid(s))
        for reverse in (True, False):
            a, b = (post, old) if reverse else (old, post)
            check(delta(v, ok, generate, e, reverse),
                  {('+', s) for s in b-a} | {('-', s) for s in a-b})


def graph_cases(n, r):
    v = frozenset(range(n))
    for edges in subsets(list(map(frozenset, combinations(v, r)))):
        def valid(s):
            return all(frozenset(a) in edges for a in combinations(s, r))
        model = triples(edges) if r == 3 else pairs(lambda i, j: {i, j} in edges)
        instance(v, model, valid, edges, r == 3)


def signed_and_ordered():
    v = frozenset(range(4))
    choices = list(combinations(v, 2))
    for data in product([None, 0, 1], repeat=len(choices)):
        signs = {frozenset(p): b for p, b in zip(choices, data) if b is not None}
        arcs = {p if b else p[::-1] for p, b in zip(choices, data) if b is not None}

        def balanced(s):
            return any(all(signs.get(frozenset((i, j))) == (int(i in t) ^ int(j in t))
                           for i, j in combinations(s, 2)) for t in subsets(s))

        def ordered(s):
            return any(all(p in arcs for p in combinations(seq, 2))
                       for seq in permutations(s))

        instance(v, signed(lambda i, j: signs.get(frozenset((i, j)))), balanced, signs)
        instance(v, tournament(lambda i, j: (i, j) in arcs), ordered, signs)


def bicliques():
    a, b = frozenset(range(3)), frozenset(range(3, 6))
    for edges in subsets(list(product(a, b))):
        rows = {i: frozenset(j for j in b if (i, j) in edges) for i in a}
        cols = {j: frozenset(i for i in a if (i, j) in edges) for j in b}

        def solutions(graph):
            return oracle(a | b, lambda s: set(product(s & a, s & b)) <= graph)

        old = solutions(edges)
        # Universal endpoints convert each closed pair to one birth, two losses.
        post = edges | set(product(a, [7])) | set(product([6], b)) | {(6, 7)}
        v = a | b | {6, 7}

        def enlarged(graph):
            return oracle(v, lambda t: set(product(t & (a | {6}), t & (b | {7}))) <= graph)

        after, before = enlarged(post), enlarged(post - {(6, 7)})
        assert len(after - before) == len(old)
        assert len(before - after) == 2 * len(old)
        for x, y in set(product(a, b)) - edges:
            check(biclique_losses(rows, cols, x, y), old - solutions(edges | {(x, y)}))


def formula(clauses, freeze=False):
    # x, y, shield, two pairs of literals, then one vertex per clause
    n = 7 + len(clauses)
    edges = set(combinations(range(n), 2)) - {(0, 1), (0, 2), (3, 4), (5, 6)}
    for c, clause in enumerate(clauses, 7):
        edges.remove((1, c))
        edges.difference_update((i, c) for i in clause)
    v = set(range(n))
    if freeze:
        for e in list(edges):
            for _ in range(2):
                block = list(range(len(v), len(v)+n))
                v.update(block)
                edges.update(combinations([*e, *block], 2))
        for g in (edges, edges | {(0, 1)}):
            assert set(labels(v, map(set, g)).values()) == {n + 1}
            truss = labels(g, triangle_motifs(g))
            assert all(truss[e] == n for e in edges)
    old = maximal_cliques(v, edges)
    post = maximal_cliques(v, edges | {(0, 1)})
    assignments = [frozenset(t) for t in product((3, 4), (5, 6))]
    assert post - old == {t | {0, 1} for t in assignments}
    assert old - post == {t | {0} for t in assignments if all(t & c for c in clauses)}


def guarded():
    # All forbidden families of nonempty sets on three vertices, rank <= 3.
    v = frozenset(range(3))
    e = frozenset(range(3, 6))
    domain = frozenset(range(9))
    for h in subsets(list(subsets(v))[1:]):
        def independent(t):
            return all(not f <= t for f in h)
        expected = {('+', t | e) for t in oracle(v, independent)}
        allowed = {t for t in map(frozenset, combinations(domain, 3))
                   if independent(t) and all(i+3 not in t for i in e & t)}
        check(delta(domain, *triples(allowed), e), expected)


if __name__ == '__main__':
    graph_cases(5, 2)
    graph_cases(5, 3)
    signed_and_ordered()
    bicliques()
    guarded()
    for clauses in product(list(subsets(range(3, 7))), repeat=2):
        formula(clauses)
    for clauses in ([], [{3}, {4}], [{3, 5}, {4}]):
        formula(clauses, freeze=True)
    print('PASS. 1024 graphs, 1024 triple systems, 729 signed and 729 oriented '
          'graphs, 512 bipartite graphs, 128 forbidden families, 256 formulas and 3 frozen hosts.')
