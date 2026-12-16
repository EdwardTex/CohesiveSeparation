"""Independent finite checks for the mutual support theorem."""
from itertools import combinations, product
from random import Random
from collections import Counter
from mutual_support import (graph, classify, peel, messages, choices, triangle_spokes,
                            TreeStream, matrix, twisted, routes, feedback)


def subsets(xs):
    xs = list(xs)
    for q in range(len(xs) + 1):
        yield from map(set, combinations(xs, q))


def reachable(h, a, b, skip):
    todo = [a]
    for u in todo:
        todo.extend(v for v in h[u] if {u, v} != skip and v not in todo)
    return b in todo


def check_host(h, g, tree):
    alive = peel(h, g)
    assert alive == messages(h, g) == triangle_spokes(h, g)
    full = set().union(*choices(h, g))
    assert full <= alive
    if tree:
        assert full == alive
    return alive, full


def check_peers(h, g, tree, after):
    for x, y in product(g, repeat=2):
        if x == y or x[0] != y[0] or not g[x] or g[x] != g[y]:
            continue
        for v in list(g[x]):
            g[x].remove(v)
            g[v].remove(x)
            old = check_host(h, g, tree)
            for s, t in zip(old, after):
                assert t == s | ({x} if y in s else set())
            g[x].add(v)
            g[v].add(x)


def reductions(h, a, b):
    left = next(iter(h[a] - {b}))
    right = next(iter(h[b] - {a}), None)
    for e in subsets(product(range(2), repeat=2)):
        for rows in subsets(range(2)):
            g = matrix(h, a, b, e, rows, (), 2, left)
            target = {j for i, j in e if i in rows}
            for s in (peel(h, g), set().union(*choices(h, g))):
                assert {j for t, j in s if t == b} == target
            if right is None:
                continue
            for cols in subsets(range(2)):
                g = matrix(h, a, b, e, rows, cols, 2, left, right)
                assert bool(target & cols) == bool(peel(h, g)) == bool(list(choices(h, g)))


def cycle(h, a, b):
    g, (x, y) = twisted(h, a, b, 2)
    assert peel(h, g) == set(g) and not list(choices(h, g))
    g[x].add(y)
    g[y].add(x)
    assert peel(h, g) == set(g) and len(list(choices(h, g))) == 2 ** (len(h) - 2)


def check_gates(h, kind):
    paths = routes(h)
    assert len(paths) == (2 if kind == "P" else 1)
    for bits in product((False, True), repeat=2):
        g, (root, first) = feedback(h, bits)
        base = {(i, 0) for i in h}
        assert peel(h, g) == base
        g[root].add(first)
        g[first].add(root)
        new = peel(h, g)
        assert new == triangle_spokes(h, g)
        assert (new != base) == (root in new) == (all(bits) if kind == "P" else any(bits))


def strict_interval():
    # Two triangles sharing a type. Each disjoint copy twists one triangle.
    h = graph(range(5), [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0)])
    left = graph(range(5), [(0, 1), (1, 2), (2, 0)])
    g = {}
    for k, edge in enumerate([(1, 2), (3, 4)]):
        w, _ = twisted(h, *edge, 1)
        names = {u: (u[0], (k, u[1])) for u in w}
        g.update({names[u]: {names[v] for v in w[u]} for u in w})
    live = peel(h, g)
    full = set().union(*choices(h, g))
    # Follow required edges only. The partial template has three constrained types.
    todo = list({xs[0] for xs in choices(left, g)})
    seen = set(todo)
    for u in todo:
        for v in g[u] - seen:
            seen.add(v)
            todo.append(v)
    middle = live & seen
    assert not full and full < middle < live == set(g)
    assert middle == {v for v in g if v[1][0] == 1}


def main():
    strict_interval()
    check_gates(graph(range(8), [(0, 1), (1, 2), (2, 0), (2, 3), (3, 4),
                                  (4, 5), (5, 6), (6, 7), (7, 5)]), "P")
    rng = Random(263)
    count = Counter()
    for n in range(1, 6):
        for edges in subsets(combinations(range(n), 2)):
            h = graph(range(n), edges)
            if any(not reachable(h, 0, i, set()) for i in h):
                continue
            kind, glob, member = classify(h)
            count[kind] += 1
            assert glob == (max(map(len, h.values())) != n-1 or len(edges) != n-1)
            assert member == (max(map(len, h.values())) >= 2)
            cyc = [(a, b) for a, b in edges if reachable(h, a, b, {a, b})]
            assert (kind == "AC0") == (not cyc)
            if cyc:
                assert (kind == 'NL') == all(sum(i in e for e in cyc) <= 2 for i in h)
                cycle(h, *cyc[0])
                check_gates(h, kind)
            if n <= 4 and member:
                a, b = max(((a, b) for a in h for b in h[a]),
                           key=lambda e: (min(len(h[i]) for i in e), len(h[e[0]])))
                reductions(h, a, b)
            nodes = list(product(h, range(2)))
            possible = [(v, w) for v, w in combinations(nodes, 2) if w[0] in h[v[0]]]
            samples = (subsets(possible) if n <= 3 else
                       (rng.sample(possible, rng.randrange(len(possible)+1)) for _ in range(4)))
            for selected in samples:
                g = graph(nodes, selected)
                after = check_host(h, g, not cyc)
                check_peers(h, g, not cyc, after)
                if not cyc:
                    stream = TreeStream(h, nodes)
                    for x, y in selected:
                        old = stream.live.copy()
                        flag = stream.insert(x, y)
                        assert stream.live == peel(h, stream.g)
                        assert flag == bool(stream.live - old)
                    assert stream.live == after[0]
    assert sum(count.values()) == 1 + 1 + 4 + 38 + 728
    print('PASS. Connected labelled templates through five types', dict(count))


if __name__ == '__main__':
    main()
