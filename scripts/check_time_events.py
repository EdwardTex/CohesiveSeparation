"""Independent event peeling, including full-scale checks on small streams."""
from collections import defaultdict, deque
from itertools import product

from check_caps import labels, triangle_motifs


def pair(a, b):
    assert a != b
    return (a, b) if a < b else (b, a)


def edge_core(events, radius, threshold):
    star = defaultdict(set)
    for e in events:
        for x in e:
            star[x].add(e)
    counts, live = {}, set(events)
    queue = deque()
    for e in events:
        for x in e:
            counts[e, x] = sum(abs(events[f]-events[e]) <= radius for f in star[x])
            if counts[e, x] < threshold:
                queue.append(e)
    while queue:
        e = queue.popleft()
        if e not in live:
            continue
        live.remove(e)
        for x in e:
            star[x].remove(e)
            for f in star[x]:
                if abs(events[e]-events[f]) <= radius:
                    counts[f, x] -= 1
                    if counts[f, x] < threshold:
                        queue.append(f)
    return live


def wiring(n, matrix):
    counter = iter(range(2*n*n + 2*n))
    inputs = [next(counter) for _ in range(n)]
    rows = [[next(counter) for _ in range(n)] for i in range(n)]
    cols = [[next(counter) for _ in range(n)] for i in range(n)]
    outputs = [next(counter) for _ in range(n)]
    arcs = {(a, b): 0 for chain in [inputs, *rows, *cols, outputs]
            for a, b in zip(chain, chain[1:])}
    arcs.update({(rows[i][j], cols[j][i]): 2 for i, j in matrix})
    switches = list(zip(inputs, (r[0] for r in rows)))
    switches.extend(zip((c[-1] for c in cols), outputs))
    switches.append((outputs[-1], inputs[0]))
    return outputs[-1]+1, arcs, switches


def wires(size, arcs, switches):
    events = {(2*x, 2*x+1): 1 for x in range(size)}
    m = 2*size
    keys = []
    for (x, y), t in [*arcs.items(), *((a, 2) for a in switches[:-1]), (switches[-1], 0)]:
        edges = [pair(2*x+1, m), (m, m+1), (m+1, m+2), (m+2, m+3), pair(m+3, 2*y)]
        events.update(zip(edges, [t, 1, 2, 1, t]))
        if (x, y) not in arcs:
            keys.append(edges[2])
        m += 4
    for i in range(m):
        for j in (m+1, m+2):
            events[i, j] = 0
            events[m, j] = 2
        m += 3
    assert not list(triangle_motifs(set(events)))
    return events, keys, (0, 1)


def tiles(asks, guard=False, *, rims=None):
    """One punctured square torus per gate. Each input gives two holes."""
    holes = [[] for _ in asks]
    for i, clauses in enumerate(asks):
        for j, options in enumerate(clauses):
            holes[i].append((i, j))
            for producer in options:
                holes[producer].extend([(i, j)]*2)
    events, ports, expected = {}, {}, set()
    links, probes, ids = [], [], {}
    for a, slots in enumerate(holes):
        width, height = 4*len(slots)+4, 4
        cells = {(4*j, 0): g for j, g in enumerate(slots)}
        rim = {}

        def border(i, j):
            return [(0, i, j), (1, i, j), (0, i+1, j), (2, i+1, j),
                    (0, i+1, j+1), (1, i, j+1), (0, i, j+1), (2, i, j)]

        for (i, j), g in cells.items():
            for r, p in enumerate(border(i, j)):
                assert p not in rim
                rim[p] = ('rim', g, r)

        def name(p):
            t, i, j = p
            code = t, i % width, j % height
            label = rim.get(code, (a, *code))
            return ids.setdefault(label, len(ids))

        flags = set()
        for i, j in product(range(width), range(height)):
            if (i, j) in cells:
                continue
            f = name((3, i, j))
            loop = list(map(name, border(i, j)))
            for r, (x, y) in enumerate(zip(loop, loop[1:]+loop[:1])):
                v, e = (y, x) if r % 2 else (x, y)
                triple = pair(v, e), pair(e, f), pair(v, f)
                for t, edge in enumerate(triple):
                    assert events.setdefault(edge, t) == t
                flags.add(frozenset(triple))
            if (i, j) == (width-2, 2):
                links.append(pair(loop[0], f))
                probes.append(pair(loop[4], f))
        assert not flags & expected
        expected |= flags
        # Full flags within each gate must communicate over two-face edges.
        incident = defaultdict(set)
        for flag in flags:
            for e in flag:
                incident[e].add(flag)
        # Local shared rims can have two flags from the same producer.
        # Exclude the shared links using the global interface list.
        for (i, j), g in cells.items():
            loop = list(map(name, border(i, j)))
            ports[g] = {pair(x, y) for x, y in zip(loop, loop[1:]+loop[:1])}
        private = set(incident)-set().union(*(ports[g] for g in slots))
        seen, stack = set(), [next(iter(flags))]
        assert all(len(incident[e]) == 2 for e in private)
        while stack:
            f = stack.pop()
            if f in seen:
                continue
            seen.add(f)
            for e in f & private:
                stack.extend(incident[e]-seen)
        assert seen == flags
    if guard:
        m = len(ids)
        for x, t in product(range(len(ids)), range(3)):
            for y, z in product([x, *range(m, m+7)], range(m+7, m+15)):
                events[y, z] = t
            m += 15
    triangles = {frozenset(t) for t in triangle_motifs(set(events))}
    assert triangles == expected
    assert all({events[e] for e in t} == {0, 1, 2} for t in triangles)
    incidence = defaultdict(set)
    for f in triangles:
        for e in f:
            incidence[e].add(f)
    for g, port in ports.items():
        assert all(len(incidence[e]) == 1+2*len(asks[g[0]][g[1]]) for e in port)
    for e in links:
        assert len(incidence[e]) == 2 and events[e] == 2
        for t in incidence[e]:
            assert all(len(incidence[x]) == 2 for x in t)
    if rims is not None:
        rims.update(ports)
    return events, links, probes, triangles


def temporal_truss(size, arcs, switches):
    names = sorted(arcs)+switches
    asks = [[[]] for _ in range(size)]
    for i, (x, y) in enumerate(names):
        asks[x][0].append(size+i)
        asks.append([[y]])
    E, L, P, T = tiles(asks)
    return E, L[-len(switches):], P[0], T


def check_matrix(n, matrix, truss):
    domain = wiring(n, matrix)
    if truss:
        events, links, probe, tris = temporal_truss(*domain)
    else:
        events, links, probe = wires(*domain)
    cache = {}
    for mask in range(1 << (2*n+1)):
        absent = {key for i, key in enumerate(links) if not mask >> i & 1}
        assert all(events[key] == 2 for key in absent)
        edges = set(events)-absent
        positive = bool(mask >> (2*n)) and any(mask >> i & 1 and mask >> (n+j) & 1
                                               for i, j in matrix)
        if truss:
            levels = labels(edges, (f for f in tris if not f & absent))
            assert min(levels.values()) >= 1 and max(levels.values()) <= 2
            assert (levels[probe] == 2) == positive == (max(levels.values()) == 2)
        else:
            restricted = {e: events[e] for e in edges}
            assert not edge_core(restricted, 0, 2)
            mid = edge_core(restricted, 1, 2)
            assert bool(mid) == positive == (probe in mid)
            assert edge_core(restricted, 2, 2) == edges
            assert not edge_core(restricted, 2, 3)
        cache[mask] = positive
    return len(cache)


def rings(asks):
    contacts = [[] for _ in asks]
    count = 0
    for i, guards in enumerate(asks):
        contacts[i] += [count]*3
        count += 1
        for options in guards:
            contacts[i].append(count)
            for source in options:
                contacts[source] += [count]*3
            count += 1
    edges, keys = set(), []
    for row in contacts:
        cycle = list(range(count, count+len(row)))
        count += len(row)
        edges.update(zip(row, cycle))
        edges.update(pair(x, y) for x, y in zip(cycle, cycle[1:]+cycle[:1]))
        keys.append(tuple(cycle[:2]))
    return edges, keys


def feedback(bits):
    # Gate zero asks for the output. Every input depends on gate zero.
    asks = [[[7]]] + [[[0]] if b else [[]] for b in bits] + [[[1, 2]], [[3], [4]], [[5, 6]]]
    yes = (bits[0] or bits[1]) or (bits[2] and bits[3])
    edges, keys = rings(asks)
    for k in (3, 4, 5):
        V = set().union(*edges)
        graph = set(edges)
        for u in range(len(V), len(V)+k-3):
            graph.update((v, u) for v in V)
            V.add(u)
        def levels(snapshot):
            core = labels(V, map(set, snapshot))
            return {e: min(core[x] for x in e) for e in snapshot}
        old, new = levels(graph-{keys[0]}), levels(graph)
        assert (new[keys[-1]] >= k) == yes == any(old[e] != new[e] for e in old)
    E, L, P, T = tiles(asks)
    old = labels(set(E)-{L[0]}, (f for f in T if L[0] not in f))
    new = labels(set(E), T)
    assert set(old.values()) == {1}
    assert (new[P[-1]] >= 2) == yes == any(old[e] != new[e] for e in old)


def main():
    for truss in (False, True):
        for n in (1, 2):
            pairs = list(product(range(n), repeat=2))
            total = sum(check_matrix(n, {e for i, e in enumerate(pairs) if mask >> i & 1}, truss)
                        for mask in range(1 << len(pairs)))
            print('Truss' if truss else 'Core', n, total, 'snapshots OK', flush=True)
    for mask in range(16):
        bits = [bool(mask >> i & 1) for i in range(4)]
        feedback(bits)
        asks = [[] if b else [[]] for b in bits]+[[[0, 1]], [[2], [3]], [[4, 5]]]
        E, L, P, T = tiles(asks)
        values = bits + [bits[0] or bits[1], bits[2] and bits[3]]
        values.append(values[4] or values[5])
        result = labels(set(E), T)
        assert [result[p] == 2 for p in P] == values
    E, L, P, T = tiles([[[]]], guard=True)
    for state in (E, {e: t for e, t in E.items() if e != L[0]}):
        for d in range(3):
            assert edge_core(state, d, 8) == set(state)
            assert not edge_core(state, d, 9)
    print("PASS. 16 circuits, 16 feedback cases per family and fully padded host.")


if __name__ == "__main__":
    main()
