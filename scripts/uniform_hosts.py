"""Uniform hypergraph constructors. Edges are immutable sets of vertex IDs."""
from itertools import combinations, count, product

from check_time_events import tiles, pair


def complete(V, r):
    return set(map(frozenset, combinations(V, r)))


def blanket(H, r, m):
    """One private complete hypergraph of order m per current vertex."""
    out = H.copy()
    V = set().union(*H)
    fresh = count(max(V)+1)
    for x in V:
        out |= complete([x]+[next(fresh) for _ in range(m-1)], r)
    return out


def core(asks, r, k, switches):
    """Each gate has a ring. The private break is a single hyperedge."""
    fresh = count()
    contacts = [[next(fresh)] * 5 for _ in asks]
    for i, guards in enumerate(asks):
        for options in guards:
            q = next(fresh)
            contacts[i].append(q)
            for j in options:
                contacts[j].extend((q, q))
    H, keys, probes = set(), [], []
    for row in contacts:
        belt = [next(fresh) for _ in row]
        extra = [next(fresh) for _ in range(r-3)]
        for j, x in enumerate(row):
            edge = frozenset([x, belt[j-1], belt[j], *extra])
            if j == 2:
                keys.append(edge)
            H.add(edge)
        probes.append(belt[0])
    base = set().union(*H)
    for i in switches:
        for x in keys[i]:
            H.add((keys[i]-{x}) | {next(fresh)})
    for x, _ in product(base, range(k-2)):
        aux = [next(fresh) for _ in range(r+k)]
        H.update(complete(aux, r))
        H.add(frozenset([x, *aux[:r-1]]))
    return H, keys, probes, base


def graph(asks, k):
    """Logical triangle support plus k-2 universal neighbors.

    Also list the cliques covering every clique of the all-on graph.
    """
    E, L, P, flags = tiles(asks)
    edges = set(E)
    V = set().union(*edges)
    fresh = count(max(V)+1)
    join = [next(fresh) for _ in range(k-2)]
    clusters = [frozenset(join).union(*t) for t in flags]
    aux = {pair(x, y) for x, y in product(V, join)} | set(combinations(join, 2))
    for x, y in sorted(aux):
        block = frozenset([x, y]+[next(fresh) for _ in range(k)])
        clusters.append(block)
        edges.update(combinations(sorted(block), 2))
    return edges, L, P, clusters, set(E)


def simplex(asks, r, k, shield=False):
    edges, keys, probes, clusters, logical = graph(asks, k)
    fresh = count(max(map(max, edges))+1)
    A = frozenset(next(fresh) for _ in range(r-2))
    lift = {e: A.union(e) for e in edges}
    H = set(lift.values())
    for C, i in product(clusters, A):
        # The maximal all-on graph cliques have order k+1 or k+2.
        # At least one new vertex protects the anchor-deleted facet.
        B = (A-{i}) | C | {next(fresh) for _ in range(max(1, k+3-len(C)))}
        H.update(complete(B, r))
    if shield:
        # Tighten the blanket order using the actual all-on degeneracy.
        from check_caps import labels
        from math import comb
        d = max(labels(set().union(*H), H).values())
        m = r+1
        while comb(m-1, r-1) < d:
            m += 1
        H = blanket(H, r, m)
    return H, [lift[e] for e in keys], [lift[e] for e in probes], {lift[e] for e in logical}


def intersection(asks, r, k, switches, shield=False):
    edges, keys, probes, _, logical = graph(asks, k)
    fresh = count(max(map(max, edges))+1)
    tags = {e: [next(fresh) for _ in range(r-2)] for e in sorted(edges)}
    occupied, aux = set(), set()
    for i in switches:
        x, y = keys[i]
        z = next(z for z in sorted(set().union(*edges)) if z not in (x, y)
                 and pair(x, z) in edges and pair(y, z) in edges)
        a, b = pair(x, z), pair(y, z)
        assert a not in occupied and b not in occupied
        occupied.update([a, b])
        w = next(fresh)
        tags[a][0] = tags[b][0] = w
        key = frozenset([x, y, *tags[x, y]])
        for v in key:
            aux.add((key-{v}) | {next(fresh) if v in (x, y) else w})
    lift = {e: frozenset([*e, *tags[e]]) for e in edges}
    H = set(lift.values()) | aux
    if shield:
        H = blanket(H, r, r+1)
    return H, [lift[e] for e in keys], [lift[e] for e in probes], {lift[e] for e in logical}
