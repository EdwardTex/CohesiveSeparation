"""Exhaust small simple hosts. Recompute actual cliques and peeling independently."""
from collections import defaultdict
from heapq import heapify, heappop, heappush
from itertools import combinations
from math import comb

from check_caps import labels
from frozen_rank import FrozenRank, intersection_arms, lift, raise_gap, sets


def faces(n, p, records):
    out = {}
    for r in range(p, n+1):
        out[r] = {s for s in sets(range(n), r) if all(f in records for f in sets(s, p))}
        if not out[r]:
            break
    return out


def levels(table, r, gap):
    # Recompute from scratch. Each complete witness vanishes at its first deletion.
    incidence = defaultdict(list)
    alive = {}
    for s in table.get(r+gap, ()):
        alive[s] = list(sets(s, r))
        for f in alive[s]:
            incidence[f].append(s)
    degree = {f: len(incidence[f]) for f in table.get(r, ())}
    queue = [(v, f) for f, v in degree.items()]
    heapify(queue)
    result, k = {}, 0
    while queue:
        v, f = heappop(queue)
        if f in result:
            continue
        k = max(k, v)
        result[f] = k
        for s in incidence[f]:
            for g in alive.pop(s, ()):
                if g != f:
                    degree[g] -= 1
                    heappush(queue, (degree[g], g))
    return result


def facets(table):
    return {f for r, row in table.items() for f in row
            if not any(f < g for g in table.get(r+1, ()))}


def peers(records, x, u):
    return {e-{x} for e in records if x in e} == {e-{u} for e in records if u in e}


def small():
    n, p = 5, 3
    all_edges = list(sets(range(n), p))
    checked = 0
    graphs = [{e for j, e in enumerate(all_edges) if mask >> j & 1}
              for mask in range(1 << len(all_edges))]
    tables = [faces(n, p, graph) for graph in graphs]
    labs = [levels(t, p, 1) for t in tables]
    for mask, graph in enumerate(graphs):
        index = FrozenRank(n, p, graph)
        def visit(cur, depth):
            nonlocal checked
            for i, e in enumerate(all_edges):
                if e in graphs[cur]:
                    continue
                new = cur | (1 << i)
                if not labs[cur].items() <= labs[new].items():
                    continue
                for x in e:
                    for u in set(range(n))-e:
                        if not peers(graphs[new], x, u):
                            continue
                        checked += 1
                        saved = index.name[:], index.count[:]
                        answer = index.insert(e, x, u)
                        assert answer == (sum(e <= f for f in facets(tables[new])) > 1)
                        if depth > 1:
                            visit(new, depth-1)
                        index.name, index.count = saved
        visit(mask, 3)
    return checked


def large(p, gap, early):
    m = max(3, 2*gap)
    u, d, x, y = 0, p, p+m, p+m+1
    anchors = frozenset(range(1, p))
    # Allow one substitute for a missing anchor. For different holes
    # there is also a separate sheet omitting 1, with its own substitutes.
    missing = (anchors-{1}) | {u} if early else anchors
    guard = dict(enumerate(sorted(anchors | missing), y+1))
    n = y+1+len(guard)
    more = dict(enumerate(sorted(anchors & missing), n)) if early else {}
    n += len(more)
    part = {x: u, y: d, **guard, **more}
    first = next(k for k, v in guard.items() if v == 1)

    def valid(f):
        if early and (set(more) & f):
            if len(set(more) & f) > 1 or 1 in f or (set(guard) & f) - {first}:
                return False
        return len(set(guard) & f) <= 1 and len({part.get(z, z) for z in f}) == p
    graph = {f for f in sets(range(n), p) if valid(f)}
    steps = [(missing | {y}, y, d), (anchors | {x}, x, u)]
    graph.difference_update(e for e, _, _ in steps)
    idx = FrozenRank(n, p, graph, gap)
    row = idx.rows[u, anchors]
    assert not row.split and bool(row.early[x]) == early
    if not early:
        assert d in row.watch
    before = faces(n, p, graph)
    for e, moved, peer in steps:
        graph.add(e)
        assert peers(graph, moved, peer)
        after = faces(n, p, graph)
        for i in range(1, gap+1):
            old, new = levels(before, p, i), levels(after, p, i)
            assert old.items() <= new.items(), (p, gap, early, e, old.items()-new.items())
        assert idx.insert(e, moved, peer) == (sum(e <= f for f in facets(after)) > 1)
        before = after
    assert idx.count[d] == 2


def balanced(p, groups, graph, edge, x, u):
    n = sum(map(len, groups))
    b = max(map(len, groups))
    N, host, z = lift(groups, graph, p)
    e = z | edge
    assert peers(host | {e}, x, u)
    after = faces(N, p, host | {e})
    before = faces(N, p, host)
    assert facets(before) <= facets(after)
    for t, base in ((before, graph), (after, graph | {edge})):
        low = faces(n, 2, base)
        assert {f-z for f in facets(t) if z <= f} == facets(low)
        for r, row in t.items():
            for gap in range(1, max(t)-r+1):
                lab, ref = levels(t, r, gap), levels(low, r-len(z), gap)
                for f in row:
                    want = ref[f-z] if z <= f else b**gap * comb(n+len(z)-r, gap)
                    assert lab[f] == want, (r, gap, f, lab[f], want)


def check_arms(p):
    # T=4 dominates M^2 and cM for two potential records and group width two.
    groups = [[0, 1]] + [[x] for x in range(2, p+1)]
    arms = intersection_arms(groups, p, 4)
    anchors = frozenset(range(2, p+1))
    assert peers(arms, 0, 1)
    for active in (1, 2):
        records = list(arms | {anchors | {j} for j in range(active)})
        adj = [set() for e in records]
        for i, j in combinations(range(len(records)), 2):
            if records[i] & records[j]:
                adj[i].add(j)
        triples = [frozenset((e, records[j], records[k]))
                   for i, e in enumerate(records) for j in adj[i]
                   for k in adj[i] & adj[j] if not (e & records[j] & records[k])]
        assert set(labels(records, triples).values()) == {4}
        # All simplices would have to appear as the union of two records.
        domain = set(records)
        for i, e in enumerate(records):
            for j in adj[i]:
                f = e | records[j]
                if len(f) == p+1:
                    assert not all(g in domain for g in sets(f, p))



def graph_cliques(n, graph, size):
    """Enumerate only cliques of the requested size, with no part information."""
    nbr = [set() for _ in range(n)]
    for e in graph:
        i, j = sorted(e)
        nbr[i].add(j)

    def visit(prefix, candidates):
        if len(prefix) == size:
            yield frozenset(prefix)
        elif len(prefix) + len(candidates) >= size:
            for v in candidates:
                yield from visit(prefix+[v], candidates & nbr[v])
    return visit([], set(range(n)))


def check_gap(h):
    groups = [[0, 1], [2, 3], [4, 5]]
    base = {frozenset((x, y)) for a, b in combinations(groups, 2) for x in a for y in b}
    edge = frozenset((0, 2))
    n, graph = raise_gap(groups, base-{edge}, h, 2)
    assert peers(graph | {edge}, 0, 1)
    for original, host in [(base-{edge}, graph), (base, graph | {edge})]:
        table = {2: host, 2+h: graph_cliques(n, host, 2+h)}
        actual = levels(table, 2, h)
        expected = levels(faces(6, 2, original), 2, 1)
        assert {f: actual[f] for f in original} == expected
        assert all(actual[f] == 6**h for f in host-original)



if __name__ == '__main__':
    count = small()
    print(f'PASS. {count} legal prefixes from 1024 rank-three hosts')
    for p in (3, 4):
        for gap in (1, 2):
            for early in (False, True):
                large(p, gap, early)
        balanced(p, [[0, 1], [2], [3], [4]], {frozenset(e) for e in
                 [(1, 2), (1, 3), (0, 3), (2, 3), (0, 4), (1, 4), (3, 4)]}, frozenset({0, 2}), 0, 1)
    print('PASS. 8 long-link histories and 2 balanced lifts')
    for h in (1, 2, 3):
        check_gap(h)
    print('PASS. 3 witness gaps on the tripartite switch')
    for p in (3, 4):
        check_arms(p)
    print('PASS. 4 grouped intersection hosts')
