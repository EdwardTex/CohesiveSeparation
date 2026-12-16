"""Physical tests for the sample criterion, the exceptional low layer and lifts."""
from itertools import combinations, product

from check_hub_truss import Host
from check_twin_stream import host
from tag_channels import (amplify, edge, gates, peel, records, safe, tagged_core,
                          triangles, truss, walk_core)


def star(edges, x):
    return {next(iter(e-{x})) for e in edges if x in e}


def local():
    count = [0, 0, 0]
    # Exactly three independent possible centres, one edited. The first
    # two assignments distinguish a repeated key from a new second key.
    for mask in range(64):
        base = {e for j, e in enumerate(records(range(4), 2)) if mask >> j & 1}
        for a, b, c, d in product(range(3), repeat=4):
            col = [(a,), (b,), (c,), (d,)]
            domain = set(range(4))
            assert tagged_core(base, domain, col, (2,)) == walk_core(base, domain, col)
            count[0] += 1
        for t, labels, quota in [
                (1, [(j % 3,) for j in range(6)], (2,)),
                (2, [(j % 2, j % 3) for j in range(7)], (2, 2)),
                (2, [(j % 3, j % 2) for j in range(7)], (3, 2))]:
            x, r = 4, 5
            full = base | {edge(v, i) for v in range(4, 5+t) for i in range(4)}
            for z in range(4):
                before = full-{edge(x, z)}
                old, new = truss(before, labels, quota), truss(full, labels, quota)
                update = new-old-{edge(x, z)}
                peers = list(range(5, 5+t))
                if safe(labels, quota, x, peers):
                    pred = {edge(r, next(iter(e-{x}))) if x in e else e for e in new}
                    assert pred == {e for e in old if x not in e}
                    for e in full:
                        q = edge(r, next(iter(e-{x}))) if x in e else e
                        assert (q in old) == (e in new)
                    count[1] += 1
                if all(
                        len({labels[v][i] for v in [x]+peers}) >= k
                        for i, k in enumerate(quota)):
                    core = tagged_core(base, set(range(4)), labels, quota)
                    assert core == star(new, x)
                    flag = z in core and any(
                        edge(z, v) in base and (edge(x, v) not in old or edge(z, v) not in old)
                        for v in core)
                    assert bool(update) == flag
                    count[2] += 1
    return count


def circuit(value):
    # Gate 0 is the control, gate 1 is AND, gate 2 is OR. Four feedback
    # inputs are enabled by the control and false literals have no options.
    inputs = [([1], [1]), ([2], [3]), ([4, 5], [4, 5])]
    inputs += [([0], [0]) if bit else ([], []) for bit in value]
    return inputs


def gate_test():
    count = 0
    for quota in ((2, 2), (2, 3), (3, 2, 2)):
        for v in product(range(2), repeat=3):
            labels, graph, g = gates(circuit(v), quota)
            domain = set(labels)
            assert (g[0] in tagged_core(graph, domain, labels, quota)) == bool(v[0] and (v[1] or v[2]))
            assert not (set(g) & tagged_core(graph, domain-{g[0]}, labels, quota))
            x = len(labels)
            labels[x] = (0,)*len(quota)
            # All nonzero first tags, all combinations in the remaining coordinates.
            for tags in product(range(1, quota[0]), *(range(k) for k in quota[1:])):
                labels[len(labels)] = tags
            full = graph | {edge(a, b) for a in domain for b in set(labels)-domain}
            edit = edge(x, g[0])
            old = truss(full-{edit}, labels, quota)
            new = truss(full, labels, quota)
            assert not star(old, x) & set(g)
            assert (edge(x, g[1]) in new-old) == bool(v[0] and (v[1] or v[2]))
            assert bool(new-old-{edit}) == bool(v[0] and (v[1] or v[2]))
            count += 1
    return count


def matrix():
    cases = 0
    for k, probe in product((2, 3), (False, True)):
        M = {(0, 1), (1, 0), (1, 1)}
        original, edits, read, _, _, groups = host(k, M, probe)
        h = edits[0][1][0]
        marks = [g[0] for g in groups]
        samples = [(g[1], 0) for g in groups]
        graph, tags, buckets = amplify(original, groups, marks, h, 2, samples)
        for bits in product(range(2), repeat=4):
            selected = [edge(*pair) for j, pair in edits if bits[j]]
            active = graph | {edge(buckets[a][0], buckets[b][0]) for a, b in selected}
            base = set(map(frozenset, original)) | set(selected)
            hit = any(bits[i] and bits[2+j] for i, j in M)
            for j in (1, k, k+1):
                want = truss(base, [(i,) for i in range(max(buckets)+1)], (j,))
                expanded = {edge(x, y) for a, b in want for x, y in product(buckets[a], buckets[b])}
                actual = truss(active, tags, (j, 2))
                assert expanded == actual
                if j == k:
                    if probe:
                        assert (edge(*(buckets[w][0] for w in read)) in actual) == hit
                    else:
                        assert bool(actual) == hit
                cases += 1
    return cases


def complete(start, width, graph, a, b):
    parts = [[a], [b], []]
    for group in parts:
        while len(group) < width:
            group.append(next(start))
    for l, r in combinations(parts, 2):
        graph.update(edge(i, j) for i, j in product(l, r))


def remote(bit, raw):
    """Send a fixed local signal out or read an external bit on the boundary."""
    # Gate 0 controls gate 1. Without feedback the raw test uses gate 0 as output.
    net = [[[1]], [[0]] if bit else [[]]] if not raw else [[[1]], [] if bit else [[]]]
    logic = Host(net, [0] if not raw else [])
    graph = set(map(frozenset, logic.edges-{logic.switch[i] for i in logic.off}))
    ids = iter(range(logic.next_id, logic.next_id+100))
    x, r = next(ids), next(ids)
    if not raw:
        col = logic.ports[0]
        row, = logic.columns[col][1]
        graph = {e for e in graph if col not in e}
        # One outside support for row--1. The cone will supply row--0.
        v = next(ids)
        graph.update((edge(row, v), edge(1, v)))
        complete(ids, 2, graph, row, v)
        complete(ids, 2, graph, 1, v)
        z, y = next(ids), next(ids)
        ring = [0, row, y, z]
        graph.update(edge(a, b) for a, b in zip(ring, ring[1:]+ring[:1]))
        neighbourhood = ring
    else:
        # Use a private two-row type-2 column from the output gate.
        z = next(j for j, (typ, group) in logic.columns.items()
                 if typ == 2 and len(group) == 2 and all(logic.owner[v] == 0 for v in group))
        ring = [0] + [next(ids) for _ in range(3)]
        graph.update(edge(a, b) for a, b in zip(ring, ring[1:]+ring[:1]))
        complete(ids, 2, graph, z, ring[2])
        neighbourhood = ring+[z]
    graph.update(edge(a, b) for a, b in product((x, r), neighbourhood))
    tags = [(i,) for i in range(max(set().union(*graph))+1)]
    edit = edge(x, z)
    old = truss(graph-{edit}, tags, (2,))
    new = truss(graph, tags, (2,))
    if raw:
        assert bool(new-old-{edit}) == (not bit)
    else:
        assert new-old-{edit}
        assert (frozenset(logic.probe[1]) in new-old) == bit


def high(bit, p, h):
    logic = Host([[[1]], [[0]] if bit else [[]]])
    graph = set(map(frozenset, logic.edges-{logic.switch[i] for i in logic.off}))
    switch = frozenset(logic.switch[0])
    probe = frozenset(logic.probe[1])
    rows = triangles(graph)
    if p == 3:
        original = graph
        z, target = switch, probe
    else:
        idx = {e: j for j, e in enumerate(graph)}
        rows = [frozenset(idx[e] for e in records(t, 2)) for t in rows]
        original = set().union(*(set(records(t, 2)) for t in rows))
        assert set(triangles(original)) == set(rows)
        z, target = {idx[switch]}, {idx[probe]}
    x, r = max(set().union(*original))+1, max(set().union(*original))+2
    full = set().union(*(set(records(t | {a}, p)) for a in (x, r) for t in rows))
    edit, query = z | frozenset({x}), target | frozenset({x})
    tags = [(i,) for i in range(r+1)]
    assert all(len(t)+1 == p+h for t in rows)
    witnesses = [t | {a} for t in rows for a in (x, r)]
    old = peel(full-{frozenset(edit)}, [s for s in witnesses if not edit <= s], tags, (2,))
    new = peel(full, witnesses, tags, (2,))
    assert not old and (frozenset(query) in new) == bit


def protected(increase_rank):
    """One public anchor or one joined point, with non-injective labels.
    Rebuild the witness list from the physical records via common extensions.
    """
    p, gap = (3, 1) if increase_rank else (2, 2)
    groups = [[0, 1], [2, 3], [4, 5]]
    base = {edge(a, b) for first, second in combinations(groups, 2)
            for a, b in product(first, second)}
    tags = [(i % 2, (i//2+i) % 2) for i in range(6)] + [(1, 1)]
    extra = frozenset({6}) if increase_rank else frozenset()
    targets = [[[6], g] for g in groups]
    if increase_rank:
        # Add one spare ordinary part. It has no principal records.
        tags.append((0, 0))
        targets = list(combinations(groups+[[7]], 3))
    width = len(tags)+1
    fixed = set()
    for shared in targets:
        parts = []
        for part in list(shared)+[[] for _ in range(gap)]:
            fresh = list(range(len(tags), len(tags)+width))
            tags.extend((i, i) for i in fresh)
            parts.append(list(part)+fresh)
        for subset in combinations(parts, p):
            fixed.update(map(frozenset, product(*subset)))
    principal = {e | extra for e in base}
    assert not fixed & principal
    host = fixed | principal
    # Generate extensions by intersecting stars, using only the records.
    stars = {}
    for e in host:
        for v in e:
            stars.setdefault(e-{v}, set()).add(v)
    rows = host
    for _ in range(gap):
        larger = set()
        for row in rows:
            ext = set.intersection(*(stars.get(t, set()) for t in records(row, p-1)))
            larger.update(row | {v} for v in ext if v > max(row))
        rows = larger
    assert {e-{0} for e in host if 0 in e} == {e-{1} for e in host if 1 in e}
    for quota in ((2, 2), (width**gap+1, 1)):
        for active in (False, True):
            absent = set() if active else {edge(0, 2)}
            edits = {e | extra for e in absent}
            want = {e | extra for e in truss(base-absent, tags, quota)}
            current = peel(host-edits, [w for w in rows if not any(e <= w for e in edits)], tags, quota)
            assert current & principal == want
            assert current & fixed == (fixed if quota[0] <= width**gap else set())



if __name__ == '__main__':
    print('PASS. Walk / copy / local tests', local())
    for flag in (True, False):
        for raw_input in (True, False):
            remote(flag, raw_input)
        high(flag, 2, 2)
        high(flag, 3, 1)
    print('PASS. Eight low-layer logic hosts')
    print('PASS. Two-channel cone circuits', gate_test())
    print('PASS. Matrix projections', matrix())
    for anchored in (False, True):
        protected(anchored)
    print('PASS. 8 protected physical lifts')
