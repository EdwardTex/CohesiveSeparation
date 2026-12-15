"""Exhaust all subgraphs of K3,3. Recompute every support label from scratch."""
from collections import defaultdict
from itertools import combinations, product


def labels(objects, motifs):
    live = set(objects)
    incidence = defaultdict(list)
    for motif in motifs:
        assert motif <= live
        for e in motif:
            incidence[e].append(motif)
    support = {e: len(incidence[e]) for e in live}
    out = {}
    k = 0
    while live:
        k = min(support[e] for e in live)
        todo = [e for e in live if support[e] == k]
        while todo:
            e = todo.pop()
            if e not in live:
                continue
            live.remove(e)
            out[e] = k
            for m in incidence[e]:
                if m - {e} <= live:
                    for f in m - {e}:
                        support[f] -= 1
                        if support[f] <= k:
                            todo.append(f)
    return out


def triangle_motifs(edges):
    adj = defaultdict(set)
    for x, y in edges:
        adj[x].add(y)
        adj[y].add(x)
    for x, y in edges:
        for z in adj[x] & adj[y]:
            if z > y:
                yield {(x, y), (x, z), (y, z)}


def butterflies(edges):
    rows = defaultdict(set)
    for r, c in edges:
        rows[r].add(c)
    pairs = defaultdict(list)
    for r, cols in rows.items():
        for c, d in combinations(sorted(cols), 2):
            for s in pairs[c, d]:
                yield set(product((s, r), (c, d)))
            pairs[c, d].append(r)


def host(H, bip):
    # Private blocks intersect their parent only at the endpoints.
    fresh = iter(range(100, 100000))
    def block(e):
        x, y = e
        a, b, c = next(fresh), next(fresh), next(fresh)
        if bip:
            return set(product([x, a], [y, b, c, next(fresh)]))
        return set(combinations(sorted([x, y, a, b, c]), 2))

    fixed, switches = set(), {}
    for i, (x, y) in enumerate(H):
        if bip:
            fixed |= block((10+i, x))
            e = (10+i, y)
        else:
            e = (x, y)
        switches[x, y] = e
        for f in block(e) - {e}:
            fixed |= block(f)
    return fixed, switches


def main():
    H = list(product(range(3), range(3, 6)))
    spokes = {(-1, x) for x in range(6)}
    for bip in (False, True):
        fixed, switches = host(H, bip)
        motifs = butterflies if bip else triangle_motifs
        for mask in range(1 << len(H)):
            G = {e for i, e in enumerate(H) if mask >> i & 1}
            core = labels(range(6), map(set, G))
            ordinary = fixed | {switches[e] for e in G}
            actual = labels(ordinary | spokes, motifs(ordinary | spokes))
            assert all(actual[e] == 3 for e in ordinary)
            assert all(actual[-1, x] == core[x] for x in range(6))
        print(motifs.__name__, '512 snapshots OK')


if __name__ == '__main__':
    main()
