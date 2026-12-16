"""Peel raw graphs after eliminating private blocks. Also test expanded blocks."""
from itertools import product
from collections import defaultdict

from check_parts import edge, core, truss
from three_profiles import Profiles, A, B, D, E, G, R, rainbow


def models(form, mask, m):
    n, clauses = form
    return {bits for bits in product(range(2), repeat=n)
            if all(not bits[i] or mask >> i & 1 for i in range(m))
            and all(any(bits[abs(v)-1] == (v > 0) for v in row) for row in clauses)}


def adjacency(edges):
    adj = defaultdict(set)
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return adj


def cliques(g, adj):
    def visit(j, vertices):
        if j == g.p:
            return 1
        return sum(visit(j+1, vertices & adj[x]) for x in vertices if g.colors[x] == j)
    return visit(0, set(adj))


def faces(g, tri, n):
    for vals in product([1, 2], repeat=2*n+1):
        t = [1]*g.p
        t[R] = vals[-1]
        t[D] = 1 if tri else 5
        for i, (a, b) in enumerate(g.data[:n]):
            t[a], t[b] = vals[2*i:2*i+2]
        yield tuple(t)


def front(rows):
    return {t for t in rows if not any(t[:j]+(v+1,)+t[j+1:] in rows
                                        for j, v in enumerate(t))}


def check(m, c, t, q, expand=False):
    g = Profiles(m, c, t, q)
    raw = g.raw | set(g.keys)
    adj = adjacency(raw)
    support = {e: [(z, edge(x, z), edge(y, z)) for z in adj[x] & adj[y]]
               for e in g.logic for x, y in [e]}
    area = g.helpers | {g.x}
    inactive = set(range(g.boundary))-set(g.y)
    linked = adjacency({e for e in g.base | set(g.keys) if area.intersection(e)
                        and not g.low.intersection(e)
                        and (set(e)-area).isdisjoint(inactive)})

    def fixed(live, quota, tri, on):
        def good(e):
            counts = [0]*g.p
            if tri:
                missing = {g.colors[v] for v in e}
                for z, a, b in support[e]:
                    if all(w in live or w in g.permanent or w in on for w in (a, b)):
                        counts[g.colors[z]] += 1
            else:
                missing = {g.colors[e]}
                for z in linked[e]:
                    if (z not in area or z in live) and (z not in g.y or edge(e, z) in on):
                        counts[g.colors[z]] += 1
            return all(v <= counts[j] or j in missing for j, v in enumerate(quota))
        while True:
            nxt = {e for e in live if good(e)}
            if nxt == live:
                return live
            live = nxt

    masks = range(1 << m)
    keys = [{e for i, e in enumerate(g.keys) if mask >> i & 1} for mask in masks]
    for mask in masks:
        assert cliques(g, adjacency(g.raw | keys[mask])) == len(models(q, mask, m))
    for tri, form in enumerate([c, t]):
        tables = [set() for _ in masks]
        probe = g.probe if tri else g.x
        for quota in faces(g, tri, form[0]):
            live = [fixed(g.logic if tri else area, quota, tri, on) for on in keys]
            for mask, row in enumerate(live):
                assert row-live[0] <= {probe} and live[0] <= row
                if probe in row:
                    tables[mask].add(quota)
        for j in range(g.p):
            if j in (R, D) or any(j in pair for pair in g.data[:form[0]]):
                continue
            a = list(next(faces(g, tri, form[0])))
            a[j] = 2
            assert probe not in fixed(g.logic if tri else area, a, tri, keys[-1])
        for mask, row in enumerate(tables):
            expect = models(form, mask, m)
            gains = row-tables[0]
            assert len(gains) == len(expect)
            assert {tuple(k[a]-1 for a, b in g.data[:form[0]]) for k in gains} == expect
            assert front(row) == front(tables[0]) | gains

    high = truss(g.colors[:g.boundary], raw)
    for j in range(g.p):
        s = [1]*g.p
        s[j] = 3
        assert not high(s)
    if expand:
        colors, extra = g.expanded()
        assert extra.isdisjoint(g.keys)
        actual = adjacency(g.snapshot(1) | extra)
        # Every potential support of a logical edge is present in the raw graph.
        for x, y in g.logic:
            assert actual[x] & actual[y] == adj[x] & adj[y]
        for x, y in g.permanent | set(g.keys) | extra:
            counts = [0]*g.p
            for z in actual[x] & actual[y]:
                if edge(x, z) not in g.logic and edge(y, z) not in g.logic:
                    if edge(x, z) not in g.keys and edge(y, z) not in g.keys:
                        counts[colors[z]] += 1
            assert all(v >= 2 or j in (colors[x], colors[y]) for j, v in enumerate(counts))
        del actual
        for j in [A, B, D, E, G, R, *g.inputs, *g.data[0]]:
            s = [1]*g.p
            s[j] = 6
            assert not core(colors, g.snapshot(1) | extra, s)
        for quota in [(1,)*g.p, *tables_for_c(g)]:
            a, b = [core(colors, g.snapshot(i) | extra, quota) for i in (0, 1)]
            assert b-a == ({g.x} if quota in tables_for_c(g) else set())
        print('Expanded vertices and all-on edges', len(colors), len(extra)+len(g.snapshot(1)))


def tables_for_c(g):
    # The expanded example requires precisely its one key.
    return {a for a in faces(g, False, 1) if a[g.data[0][0]] == 2
            and a[g.data[0][1]] == a[R] == 1}


if __name__ == '__main__':
    colors = [0, 1]
    f = rainbow(colors, 5, (0, 1))
    test = truss(colors, f)
    assert test([2]*5) == f
    for j in range(5):
        assert not test([1+2*(i == j) for i in range(5)])
    a = 1, [[1]]
    check(1, a, a, a, True)
    b = 2, [[1, 2], [-1, 2]]
    c = 2, [[1, 2, 1], [-2, -1]]
    d = 3, [[1, 2], [3, -3]]
    check(2, b, c, d)
    check(2, d, b, c)
    check(2, (2, [[]]), d, (2, [[]]))
    print('PASS. All subbatches, exact counts, retained fronts, protection and high cuts.')
