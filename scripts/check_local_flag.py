"""Verify the three edit projections on five vertices, including missing pairs."""
from itertools import combinations, product, permutations


def pairs(a):
    return combinations(sorted(a), 2)


def transitive(arcs, group):
    return any(all((order[i], order[j]) in arcs for j in range(len(order))
                   for i in range(j)) for order in permutations(group))


def directed_circuit(d, bit):
    from check_one_birth import cliques, neighbors
    from check_part_link import Circuit
    from check_parts import peel

    colors = [2, 4]+[3]*d
    u, v, w = 0, 1, d+1
    graph = {(a, b) for a, b in pairs(range(len(colors))) if a < 2}
    rows = {frozenset({u, v, i}) for i in range(2, w)}
    rows |= {frozenset({u, w}), frozenset({v, w})}
    t = (1, 1, 1, d, 1)
    g = Circuit(colors, graph, frozenset({u, v}), t, bit, rows=rows)
    x, y = g.key
    # Endpoints first, followed by the exterior, then private vertices.
    def order(a):
        return (a not in (x, y), a)

    def solve(edges):
        arcs = {(a, b) if order(a) < order(b) else (b, a) for a, b in edges}
        arcs.remove((u, w))
        arcs.add((w, u))
        triangles = cliques(g.colors, edges, 3)
        bad = {z for z in triangles if not transitive(arcs, z)}
        assert bad == {frozenset({u, v, w})}
        objects = triangles-bad
        rules = ((f-{a}, g.colors[a], [f-{b} for b in f if b != a])
                 for f in cliques(g.colors, edges, 4)
                 if all(f-{a} in objects for a in f) for a in f)
        live = peel(objects, lambda z: set(range(5))-{g.colors[a] for a in z}, rules, t)
        return objects, live, arcs

    old, pre, before = solve(g.edges)
    _, post, after = solve(g.edges | {g.key})
    adj = neighbors(g.colors, g.edges)
    common = adj[x] & adj[y]
    assert common == set(range(len(colors)))
    born = set()
    for n in range(4):
        for z in combinations(common, n):
            f = frozenset(z) | {x, y}
            if transitive(after, f) and not any(transitive(after, f | {a}) for a in common-f):
                born.add(f-{x, y})
                for a in (x, y):
                    assert any(transitive(before, (f-{a}) | {b}) for b in adj[next(iter(f-{a}))]-f)
    assert born == rows and len(born) == d+1
    assert not g.signals & pre
    assert (g.root in post) == (g.trigger in post) == bool((post & old)-pre) == bit


def check():
    groups = [v for n in range(4) for v in combinations(range(2, 5), n)]
    others = list(pairs(range(5)))[1:]
    directed = set()
    for bits in product((None, 0, 1), repeat=len(others)):
        # Normalize the sign/time on 01 to 0, and orient the edge from 0 to 1.
        data = {(0, 1): 0}
        data.update({e: x for e, x in zip(others, bits) if x is not None})
        arcs = {(v, u) if bit else (u, v) for (u, v), bit in data.items()}
        phases = {v: data[0, v] for v in range(2, 5) if (0, v) in data
                  and data[0, v] == data.get((1, v))}
        simultaneous = {v for v in phases if not phases[v]}
        cut = {v: (int((0, v) in arcs)+int((1, v) in arcs)) for v in range(2, 5)
               if (0, v) in data and (1, v) in data and not ((v, 0) in arcs and (1, v) in arcs)}
        link = {(u, v) for u, v in arcs if u in cut and v in cut and cut[u] <= cut[v]}
        for g in groups:
            a = (0, 1)+g
            ok = all(e in data for e in pairs(a))
            balanced = ok and all(data[u, v] ^ data[u, w] ^ data[v, w] == 0
                                  for u, v, w in combinations(a, 3))
            signed_link = all(v in phases for v in g) and all(
                data.get((u, v)) == phases[u] ^ phases[v] for u, v in pairs(g))
            assert signed_link == balanced
            same = all(data.get(e) == 0 for e in pairs(a))
            assert same == (all(v in simultaneous for v in g)
                            and all(data.get(e) == 0 for e in pairs(g)))
            projected = all(v in cut for v in g) and transitive(link, g)
            assert projected == (ok and transitive(arcs, a))
            if g == (2, 3, 4) and len(link) == 3:
                directed.add(projected)
    assert directed == {False, True}
    for d in (2, 3, 4):
        for bit in (False, True):
            directed_circuit(d, bit)
    print('PASS. Three projections x 19683 labelled graphs x 8 faces and 6 directed circuits.')


if __name__ == '__main__':
    check()
