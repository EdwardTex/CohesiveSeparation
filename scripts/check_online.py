"""Independent small-instance check of the two-birth online construction."""
from collections import defaultdict
from itertools import combinations, product

from check_caps import labels, triangle_motifs


def maximal_cliques(vertices, edges):
    adj = defaultdict(set)
    for x, y in edges:
        adj[x].add(y)
        adj[y].add(x)

    def visit(chosen, candidates, banned):
        if not candidates and not banned:
            yield frozenset(chosen)
            return
        pivot = max(candidates | banned, key=lambda x: len(candidates & adj[x]))
        for x in candidates - adj[pivot]:
            yield from visit(chosen + [x], candidates & adj[x], banned & adj[x])
            candidates.remove(x)
            banned.add(x)

    return set(visit([], set(vertices), set()))


def construct(n, matrix):
    counter = iter(range(2*n*n + 2*n))
    inputs = [next(counter) for _ in range(n)]
    rows = [[next(counter) for _ in range(n)] for _ in range(n)]
    cols = [[next(counter) for _ in range(n)] for _ in range(n)]
    outputs = [next(counter) for _ in range(n)]
    arcs = {(a, b) for chain in [inputs, *rows, *cols, outputs]
            for a, b in zip(chain, chain[1:])}
    arcs |= {(rows[i][j], cols[j][i]) for i, j in matrix}
    switches = list(zip(inputs, (r[0] for r in rows)))
    switches.extend(zip((c[-1] for c in cols), outputs))
    switches.append((outputs[-1], inputs[0]))
    sites = outputs[-1] + 1
    left = lambda i: 1 + 3*i
    right = lambda i: 1 + 3*(sites+i)
    base = {(left(i)+a, right(i)+b) for i in range(sites)
            for a, b in product(range(3), repeat=2) if a or b}
    base.update((left(i), right(j)) for i, j in arcs)
    updates = [(left(i), right(j)) for i, j in switches]
    assert len(set(updates)) == 2*n+1 and not base.intersection(updates)
    edges = base | {(0, x) for x in range(1, 1+6*sites)}
    blocks = {}
    for index, pair in enumerate(sorted(base | set(updates))):
        start = 1+6*sites+5*index
        inner = [start, start+1, start+2]
        blocks[pair] = frozenset([*pair, *inner])
        for x, guard in zip(pair, (start+3, start+4)):
            edges.update(combinations([x, *inner, guard], 2))
    vertices = range(1+6*sites+5*len(blocks))
    return vertices, edges, blocks, updates, (0, left(inputs[0]))


def check(n, matrix):
    vertices, initial, blocks, updates, probe = construct(n, matrix)
    assert len(vertices) <= 465*n*n
    cache = {}

    def snapshot(mask):
        if mask not in cache:
            edges = initial | {edge for i, edge in enumerate(updates) if mask >> i & 1}
            assert len(edges)*2 <= 4448*n*n
            core = labels(vertices, map(set, edges))
            assert set(core.values()) == {4}
            truss = labels(edges, triangle_motifs(edges))
            assert all(t == 3 for e, t in truss.items() if e[0] != 0)
            cache[mask] = truss, maximal_cliques(vertices, edges)
        return cache[mask]

    for bits in range(1 << (2*n)):
        yes = any(bits >> i & 1 and bits >> (n+j) & 1 for i, j in matrix)
        mask = 0
        before, old = snapshot(mask)
        assert before[probe] == 2
        for i, pair in enumerate(updates):
            if i < 2*n and not bits >> i & 1:
                continue
            mask |= 1 << i
            after, new = snapshot(mask)
            assert after.keys() - before.keys() == {pair}
            assert not old - new
            assert new - old == {frozenset([0, *pair]), blocks[pair]}
            positive = i == 2*n and yes
            assert (after[probe] == 3) == positive
            assert any(t != after[e] for e, t in before.items()) == positive
            before, old = after, new
    return len(cache)


def main():
    for n in (1, 2):
        cells = list(product(range(n), repeat=2))
        frames = sum(check(n, {e for i, e in enumerate(cells) if mask >> i & 1})
                     for mask in range(1 << len(cells)))
        print(f'n={n}: {1 << (n*n+2*n)} inputs, {frames} snapshots OK')


if __name__ == '__main__':
    main()
