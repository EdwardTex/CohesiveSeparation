"""Verify both sides of the hub and triangle multiplicity bounds on simple graphs."""
from collections import Counter
from itertools import combinations, product

from check_caps import labels, triangle_motifs
from check_one_birth import edge, neighbors


def powerset(items):
    for mask in product((0, 1), repeat=len(items)):
        yield {e for e, b in zip(items, mask) if b}


def level(edges):
    ts = list(triangle_motifs(edges))
    values = labels(edges, ts)
    return ts, {e for e in edges if values[e] >= 2}


def two_hubs(n, edges):
    adj = neighbors(range(n), edges)
    shared = adj[0] & adj[1]
    induced = {e for e in edges if set(e) <= shared}
    if (0, 1) in edges:
        return {e for x, y in induced for e in combinations([0, 1, x, y], 2)}
    core = {v for v, k in labels(shared, [set(e) for e in induced]).items() if k >= 2}
    return ({e for e in induced if set(e) <= core}
            | {(h, v) for h in (0, 1) for v in core})


class Components:
    """The support-two subgraph when edge multiplicities are at most two."""
    def __init__(self):
        self.degree = Counter()
        self.parent, self.size, self.defect = {}, {}, {}

    def add_edge(self, e):
        self.parent[e], self.size[e], self.defect[e] = e, 1, 2

    def root(self, e):
        while self.parent[e] != e:
            e = self.parent[e]
        return e

    def add_triangle(self, triangle):
        root = self.root(next(iter(triangle)))
        for e in triangle:
            self.degree[e] += 1
            assert self.degree[e] <= 2
            old = self.root(e)
            self.defect[old] -= 1
            if root != old:
                if self.size[old] > self.size[root]:
                    root, old = old, root
                self.size[root] += self.size[old]
                self.defect[root] += self.defect[old]
                self.parent[old] = root

    def alive(self, e):
        return self.defect[self.root(e)] == 0


def exhaustive(n):
    twins = thin = 0
    for edges in powerset(list(combinations(range(n), 2))):
        ts, live = level(edges)
        if all(any(x < 2 for e in t for x in e) for t in ts):
            assert two_hubs(n, edges) == live
            twins += 1
        if max(Counter(e for t in ts for e in t).values(), default=0) <= 2:
            parts = Components()
            for e in edges:
                parts.add_edge(e)
            for t in ts:
                parts.add_triangle(t)
            assert live == {e for e in edges if parts.alive(e)}
            thin += 1
    print('PASS.', twins, 'covered graphs and', thin, 'thin graphs on', n, 'vertices.')


def simulate(mat, u, v, sparse):
    # Hubs 0,1. The outside is bipartite. For sparse multiplicity each
    # matrix one becomes K2,2. For zero losses we start from a double star.
    n = len(mat)
    width = 2 if sparse else 1
    rows = [range(4+i*width, 4+(i+1)*width) for i in range(n)]
    cols = [range(4+(n+i)*width, 4+(n+i+1)*width) for i in range(n)]
    edges = {(x, y) for i in range(n) for j in range(n) if mat[i][j]
             for x in rows[i] for y in cols[j]}
    if sparse == 1:
        # Duplicate the matrix on two disjoint copies. A private middle
        # edge between universal vertices links each pair of copies.
        edges = {(rows[i][k], cols[j][k]) for i in range(n) for j in range(n)
                 if mat[i][j] for k in (0, 1)}
        offset = 4*n
        edits = []
        for pool, vec in ((cols, v), (rows, u)):
            for bit, group in zip(vec, pool):
                a, b = group
                edges.add((a+offset, b+offset))
                for x in group:
                    edges.update([(0, x+offset), (1, x+offset)])
                    if bit:
                        edits.extend([(0, x), (x, x+offset), (1, x)])
    elif sparse:
        edits = [(h, group[copy]) for copy in (0, 1)
                 for pool, vec in ((cols, v), (rows, u))
                 for b, group in zip(vec, pool) if b for h in (0, 1)]
    else:
        edges.update({(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)})
        for i in range(n):
            x, y = rows[i][0], cols[i][0]
            edges.update({(2, x), (3, y), (0, x), (0, y)})
        edits = [(1, group[0]) for pool, vec in ((cols, v), (rows, u))
                 for b, group in zip(vec, pool) if b]
    npoints = 4+(4 if sparse == 1 else 2)*n*width
    # No endpoint is an isolated maximal singleton, even on zero rows.
    edges.update((x, x+npoints) for x in range(npoints))
    npoints *= 2
    events, promoted = 0, False
    before, live = level(edges)
    assert not live
    parts = Components()
    if sparse:
        for e in edges:
            parts.add_edge(e)
        for t in before:
            parts.add_triangle(t)
    for key in edits:
        a, b = key
        adj = neighbors(range(npoints), edges)
        common = adj[a] & adj[b]
        if sparse and any(parts.degree[edge(z, x)] >= 2 for z in common for x in key):
            return "outside"
        if len(common) > 2:
            return 'outside'
        # Every born facet is either a triangle or the new edge.
        assert all(not (adj[z] & common) for z in common)
        events += max(1, len(common))
        covered = {e for t in before for e in t}
        lost = {edge(z, x) for x in key for z in common}-covered
        if sparse:
            if len(lost) > sparse:
                return "outside"
            parts.add_edge(key)
            for z in common:
                parts.add_triangle({key, edge(z, a), edge(z, b)})
        else:
            assert not lost
        edges.add(key)
        now, on = level(edges)
        assert on == two_hubs(npoints, edges)
        promoted |= bool((on-{key})-live)
        if sparse:
            assert on == {e for e in edges if parts.alive(e)}
        if not any(u[i] and v[j] and mat[i][j] for i in range(n) for j in range(n)):
            assert (sparse == 1 or not lost) and not on
        before, live = now, on
    assert events >= len(edits)
    yes = any(u[i] and v[j] and mat[i][j] for i in range(n) for j in range(n))
    assert bool(live) == promoted == yes
    if not sparse:
        assert ((2, 3) in live) == yes
    return 'yes' if yes else 'no'


def main():
    exhaustive(6)
    bits = list(product(range(2), repeat=2))
    for sparse in [2, 1, 0]:
        count = Counter()
        for a, b, u, v in product(bits, repeat=4):
            answer = simulate([a, b], u, v, sparse)
            hits = sum(u[i]*v[j]*row[j] for i, row in enumerate([a, b]) for j in range(2))
            if hits <= 1:
                assert answer == ('yes' if hits else 'no')
            count[answer] += 1
        print('PASS.', f'thin L<={sparse}' if sparse else 'lossless', count)


if __name__ == '__main__':
    main()
