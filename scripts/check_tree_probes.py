"""Recompute all layers and maximal cliques, and check fixed address budgets."""
from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random

from check_caps import labels, triangle_motifs
from tree_probes import Occupancy, ancestors, address_rank, staircase
from three_readouts import edge, TreeHost, FrozenRows

stats = Counter()
rng = Random(10531)


def maximal(adj):
    def visit(r, p, x):
        if not (p or x):
            yield frozenset(r)
            return
        pivot = max(p | x, key=lambda v: len(p & adj[v]))
        for v in p-adj[pivot]:
            yield from visit(r | {v}, p & adj[v], x & adj[v])
            p.remove(v)
            x.add(v)
    return set(visit(set(), set(range(len(adj))), set()))


def subsets(n):
    for k in range(n+1):
        for s in combinations(range(n), k):
            yield frozenset(s)


def check_graph(host, rows):
    n = len(rows)
    cases = {}
    for marked in subsets(n):
        e = host.graph(marked)
        adj = [set() for _ in range(host.n)]
        for x, y in e:
            adj[x].add(y)
            adj[y].add(x)
        core = labels(range(host.n), map(set, e))
        truss = labels(e, triangle_motifs(e))
        cliques = maximal(adj)
        spine = e - host.edges
        small = labels(host.padding, map(set, spine))
        assert all(core[v] == len(host.p)-1 for v in host.p)
        for v, pad in host.padding.items():
            assert core[v] == host.width + small[v] + isinstance(host, TreeHost)
            for a in pad:
                assert truss[edge(v, a)] == host.width
        for u, v in spine:
            assert truss[u, v] == len(host.padding[u] & host.padding[v])
        assert all(truss[p] == len(host.p)-2 for p in combinations(sorted(host.p), 2))
        if isinstance(host, TreeHost):
            assert all(core[v] == len(host.q)-1 for v in host.q)
            assert all(truss[p] == len(host.q)-2 for p in combinations(sorted(host.q), 2))
            assert all(truss[edge(host.hub, v)] == small[v] for v in small)
            for j, v in enumerate(host.points):
                hit = host.frozen or any(j in rows[i] for i in marked)
                assert (core[v] == host.width+3) == hit
                assert (truss[edge(host.hub, v)] == 2) == hit
            stats['shielded' if host.frozen else 'synchronous'] += 1
        else:
            assert set(small.values()) == {host.d}
            stats['one_birth'] += 1

        if marked:
            before = cases[frozenset()][2]
            for j, a in enumerate(host.observers):
                assert sum(a in c for c in cliques)-sum(a in c for c in before) == sum(
                    j in rows[i] for i in marked)
            for i in marked:
                x, w, u = host.switch[i]
                assert adj[x] == adj[u]
                if isinstance(host, FrozenRows):
                    assert sum(adj[v] == adj[x] for v in range(host.n)) >= host.d
                old_core, old_truss, old = cases[marked-{i}]
                births = {frozenset({x, w} | host.padding[x])}
                if isinstance(host, TreeHost):
                    births.add(frozenset({x, w, host.hub}))
                assert not old & births and old | births == cliques
                if isinstance(host, FrozenRows) or host.frozen:
                    assert core == old_core and old_truss.items() <= truss.items()
                    stats['frozen_edits'] += 1
                stats['edits'] += 1
        cases[marked] = core, truss, cliques


def check_index(parent, binary):
    n = len(parent)
    for q in range(1, 5):
        h = Occupancy(parent, q, binary=binary)
        reads = h.reads.copy()
        assert all(len(set(row)) == q for row in reads)
        live = set()
        order = list(range(n))
        rng.shuffle(order)
        for v in order + order[:4]:
            assert h.mark(v) <= q*h.k
            live.update(ancestors(parent, v))
            assert h.reads == reads and {x for x in range(n) if h.contains(x)} == live
            stats['updates'] += 1


def check_ranks():
    # Sample on a binary tree, grouping pairs of levels (R=2).
    # For each sample replace cells at rank >= d by the segment's initial
    # state. Check both the false positive and rank-hit implications.
    for h in range(2, 6):
        leaves = 4**h
        n = 2*leaves-1
        parent = [None]+[(i-1)//2 for i in range(1, n)]
        paths = {i: tuple(reversed(list(ancestors(parent, i))))[2::2]
                 for i in range(n-leaves, n)}
        for q in range(1, 5):
            s = Occupancy(parent, q, binary=True)
            touch = {x: {a for v in p for a in s.reads[v]} for x, p in paths.items()}
            freq = Counter(a for row in touch.values() for a in row)
            ranks = {a: address_rank(h, f, leaves, 2) for a, f in freq.items()}
            columns = {x: [{ranks[a] for a in s.reads[v]} for v in p] for x, p in paths.items()}
            rows = {x: {} for x in paths}
            for d in range(1, h+1):
                # Randomly partition so that each leaf is sampled once per scale.
                m = 2**(2*d-1)
                order = list(paths)
                rng.shuffle(order)
                for start in range(0, leaves, m):
                    sample = order[start:start+m]
                    s.mem.clear()
                    for x in sample:
                        s.mark(x)
                    writes = set(s.mem)
                    actual = s.mem
                    s.mem = {a: v for a, v in actual.items() if ranks.get(a, d) < d}
                    for x in sample:
                        for i in range(d, h+1):
                            v = paths[x][i-1]
                            if not s.contains(v):
                                assert any(a in writes and ranks[a] >= d for a in s.reads[v])
                                stats['preview_miss'] += 1
                        if not any(d not in columns[x][j] and s.contains(paths[x][j])
                                   for j in range(d-1, h)):
                            rows[x][d] = {d} | {ranks[a] for a in touch[x] & writes if ranks[a] > d}
                    if h <= 4:
                        live = {v for x in sample for v in paths[x][d-1:]}
                        for y, p in paths.items():
                            for j, v in enumerate(p[d-1:], d-1):
                                if d not in columns[y][j] and s.contains(v) and v not in live:
                                    assert any(a in writes and ranks[a] > d for a in s.reads[v])
                                    stats['preview_false'] += 1
            for x, query in columns.items():
                staircase(rows[x], query)
                stats['rank_paths'] += 1
    # Enumerate all small column sets with a diagonal and find minimum hits.
    for h in range(1, 6):
        for q in range(1, 4):
            for sets in product(*[[{i+1 for i in t} | {j} for t in subsets(j-1) if len(t) < q]
                                  for j in range(1, h+1)]):
                rows = {}
                for i in range(1, h+1):
                    for subset in subsets(h-i+1):
                        hit = {i+x for x in subset}
                        if all(hit & a for a in sets[i-1:]):
                            rows[i] = hit
                            break
                pairs = staircase(rows, sets)
                assert len(pairs) <= comb(max(map(len, rows.values()))+q, q)
                stats['skew'] += 1


def check_preview():
    # A decoder with genuine false positives on a partial memory. A public
    # ancestor flag predicts its whole interval live. Finer exception cells
    # restore the exact answer. Middle-rank queries must be excluded.
    for h in range(3, 7):
        leaves = 4**h
        for d in range(2, h):
            flag_width = 4**(h-d+1)
            flag_rank = address_rank(h, flag_width, leaves, 2)
            for j in range(d, h+1):
                per = 4**(h-j)
                rank = address_rank(h, per, leaves, 2)
                assert flag_rank < d <= rank
                wrong = set()
                for start in range(0, leaves, per):
                    flag = start < flag_width
                    exception = 0 < start < flag_width
                    actual = flag != exception
                    assert actual == (start == 0)
                    if flag and not actual:
                        if rank == d:
                            stats['middle_skipped'] += 1
                            continue
                        assert rank > d and exception
                        wrong.add(start)
                        stats['preview_false'] += 1
                assert len(wrong)*per == (0 if j == d else flag_width-per)


def main():
    for n in range(1, 5):
        for rest in product(*(range(i) for i in range(1, n))):
            parent = [None, *rest]
            rows = [set(ancestors(parent, x)) for x in range(n)]
            for frozen in (True, False):
                check_graph(TreeHost(parent, frozen), rows)
            check_index(parent, False)
    for n in (17, 71, 203, 512):
        check_index([None]+[(i-1)//2 for i in range(1, n)], True)
        check_index([None]+[rng.randrange(i) for i in range(1, n)], False)
        check_index([None]+list(range(n-1)), False)
    for rows in product(list(subsets(2)), repeat=2):
        for peers in (1, 2, 4):
            check_graph(FrozenRows(2, rows, peers), rows)
    check_ranks()
    check_preview()
    print('PASS. Tree probes and graph readouts', dict(stats))


if __name__ == '__main__':
    main()
