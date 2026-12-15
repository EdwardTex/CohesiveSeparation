"""Independently peel global, old, single-facet and joined-facet systems."""
from collections import Counter, defaultdict, deque
from itertools import combinations

from check_colored import Host, cap, pick, profile, subsets
from check_faces import families, maxima


def solve(facets, r, shapes, k, pins=frozenset()):
    def level(t):
        return {w for f in facets for w in pick(f, t)}

    obj = level(r)
    channels = [[set(pick(w, r)) for w in level(s)] for s in shapes]
    # Queue peeling with one retirement per witness, including repeats.
    index = defaultdict(list)
    counts = {x: [0]*len(k) for x in obj}
    for j, channel in enumerate(channels):
        for w in channel:
            for x in w:
                counts[x][j] += 1
                index[x].append((j, w))
    live = set(obj)
    queue = deque(x for x in obj if any(u < t for u, t in zip(counts[x], k)))
    while queue:
        x = queue.popleft()
        if x not in live or x in pins:
            continue
        live.remove(x)
        for j, w in index[x]:
            if w-{x} <= live:
                for y in w-{x}:
                    counts[y][j] -= 1
                    if counts[y][j] < k[j]:
                        queue.append(y)
    return obj, live


def compare(facets, e, r, shapes, k, rank):
    born = {f for f in facets if e <= f}
    old = {f for f in facets if f not in born} | {f-{z} for f in born for z in e}
    pre, before = solve(old, r, shapes, k)
    _, after = solve(facets, r, shapes, k)
    _, star = solve(born, r, shapes, k)
    seeds = {x for f in born if all(a <= b for a, b in zip(r, profile(f, len(r))))
             and all(cap(profile(f, len(r)), r, s) >= t for s, t in zip(shapes, k))
             for x in pick(f, r)}
    a = profile(e, len(r))
    growth = [i for i, c in enumerate(r) if any(s[i] > c for s in shapes)]
    d = min(r[i]-a[i] for i in growth)
    cost = min((r[i]-a[i]+2 for i in growth if a[i]), default=float('inf'))
    joint = d+2+max(0, d+2-rank)
    result = Counter(total=1)
    if len(born) < joint:
        assert after-pre == seeds-pre
        result['single'] += 1
    if len(born) < cost:
        assert after-pre == star-pre
        assert after & pre == solve(old, r, shapes, k, star & pre)[1]
        assert bool((after & pre)-before) == bool((star & pre)-before)
        result['local'] += 1
        if len(born) < joint:
            assert after & pre == solve(old, r, shapes, k, seeds & pre)[1]
            assert bool((after & pre)-before) == bool((seeds & pre)-before)
        elif after-pre-seeds:
            result['joint only'] += 1
    elif after-pre-star:
        result['external'] += 1
    return result, after, before, star, seeds


def tiny():
    count = Counter()
    for system in families(5):
        faces = {frozenset((int(v >= 2), v) for v in x) for x in system}
        facets = maxima(faces)
        for e in (frozenset([(0, 0), (0, 1)]), frozenset([(0, 0), (1, 2)])):
            if e not in faces:
                continue
            r = profile(e, 2)
            up = [(r[0]+1, r[1]), (r[0], r[1]+1)]
            for s, k in [([up[1]], [2]), (up, [1, 1]), (up, [0, 2]),
                         ([(r[0]+1, r[1]+1)], [2])]:
                count.update(compare(facets, e, r, s, k, 5)[0])
    assert count['local'] and count['joint only'] and count['external']
    print('PASS. Five-vertex complexes', dict(count))


def verify_rank(facets, p):
    # Minimal transversals of the facet complements are exactly the
    # minimal nonfaces. A ban of size <= p is enforced on every set
    # of size >= p by omitting its p-extensions.
    v = frozenset().union(*facets)
    bans = {frozenset()}
    for f in facets:
        same = {q for q in bans if q-f}
        extra = {q | {z} for q in bans-same for z in v-f}
        bans = same | {q for q in extra if not any(frozenset(t) in same
                       for n in range(1, len(q)) for t in combinations(q, n))}
    assert max(map(len, bans)) <= p
    edges = {e for f in facets for e in subsets(f, p)}
    for e in subsets(v, p):
        forbidden = any(frozenset(q) in bans for n in range(1, p+1) for q in combinations(e, n))
        assert forbidden == (e not in edges)


def split(p, d, D, separate, general=False):
    # The principal blocks need no private protection to force a change.
    r = p+D, d
    joint = (r[0]+1, d+1)
    host = Host((p, 0), r, joint, 0, 2, 1)
    y = host.ports[0]
    e = frozenset(sorted(y)[:p-1]) | {host.point(0)}
    u, v = host.point(1), host.point(1)
    both = [y | e | {z} for z in (u, v)]
    special = sorted(x for x in y if x[0] == 1)
    common = special if general else special[:p-2]
    blocks = list(both)
    for x in special:
        for f in ([both[0] | both[1]] if x in common else both):
            blocks.append(host.fill(f-{x}, (r[0]+1, d+2)))
    facets = list(blocks)
    for f in blocks:
        host.backup(f, e, facets)
    assert all(not any(f < g for g in facets) for f in blocks)
    if not general:
        verify_rank(facets, p)
    shapes = [(r[0], d+1), (r[0]+1, d)] if separate else [joint]
    k = (2, 1) if separate else (2,)
    rank = max(p, d+2) if general else p
    assert len(blocks) == d+2+max(0, d+2-rank)
    checks, after, before, star, seeds = compare(facets, e, r, shapes, k, rank)
    assert checks['joint only'] and y in after-before and y in star-seeds
    print('PASS.', 'hereditary' if general else 'uniform', p, d, D,
          'separate' if separate else 'joint', len(blocks), 'births')



def graph_check(host, shapes, k, expected):
    # Verify the block layout from the actual 2-edges. Bron-Kerbosch with
    # pivoting returns all maximal cliques, including invisible mixed ones.
    ports = set(host.ports)
    background = {x for f in host.small for x in pick(f, host.r)}
    e, = host.keys
    for x in background-ports:
        if not e <= x:
            host.blocks.append(host.fill(x, host.m))
    adj = {}
    for f in host.small+host.blocks:
        for x in f:
            adj.setdefault(x, set()).update(f-{x})

    def visit(r, p, x):
        if not p and not x:
            yield r
            return
        v = max(p | x, key=lambda a: len(p & adj[a]))
        for a in p-adj[v]:
            yield from visit(r | {a}, p & adj[a], x & adj[a])
            p.remove(a)
            x.add(a)

    facets = set(visit(frozenset(), set(adj), set()))
    born = {f for f in facets if e <= f}
    assert len(born) == expected
    for f in born:
        for z in e:
            assert any(f-{z} < t and not e <= t and
                       any(u[0] == z[0] for u in t-f) for t in facets)
    return compare(facets, e, host.r, shapes, k, 2)


def edited_growth_test():
    # One color. V=3 allows old changes, but U=4 is needed before
    # a new triple can live with insufficient capacity in every facet.
    host = Host((2,), (3,), (4,), 0, 2, 0)
    x = host.fill(set(), (3,))
    z = min(x)
    e = x-{z}
    host.keys.append(e)
    for _ in range(2):
        f = host.fill(x, (4,))
        wing = host.fill(f-{z}, host.m)
        host.small.append(f)
        host.blocks.append(wing)
        host.backup(f, e, host.blocks)
        host.backup(wing, e, host.blocks)
    _, after, _, _, seeds = graph_check(host, [host.s], [2], 4)
    assert x in after-seeds
    print('PASS. Joint support at U above the first old change budget V.')


def twin_test():
    # i and j grow in separate channels. The only changed old cell can
    # be the test port. The thresholds are both positive.
    r, e = (2, 1, 0), (1, 1, 0)
    a, b = (2, 1, 1), (3, 1, 0)
    for missing in (True, False):
        host = Host(e, r, b, 0, 6, 13)
        host.m = [8, 1, 2]
        pairs = [(u, v) for u in range(6) for v in range(6, 12)
                 if not (missing and u < 2 and v < 8)]
        host.wires(pairs+[(0, 12)])
        for port in host.ports[:12]:
            for _ in range(2):
                host.small.append(host.fill(port, a))
        y = host.ports[-1]
        key = frozenset([next(x for x in y if x[0] == 1), host.point(0)])
        host.keys.append(key)
        shared = host.fill(y | key, (8, 1, 0))
        for _ in range(2):
            f = shared | {host.point(2)}
            host.small.append(f)
            host.backup(f, key, host.blocks)
        checks, after, before, star, _ = graph_check(host, [a, b], [2, 6], 2)
        assert checks['joint only'] and y in star
        assert (y in before) != missing and y in after
        assert {x for x in after-before if not key <= x} == ({y} if missing else set())
    print('PASS. Positive simultaneous demands with distinct growing colors.')


def query_test():
    # At U=2 < V=3, the edit unconditionally activates Y. The old global
    # flag is true on both inputs. A different old port reads the circuit.
    from bipartite_gates import incidence
    for bit in (True, False):
        cells, keys, marks, base = incidence([[[1]] if bit else [[]], [[0]]], [1], 3, 3)
        n = 1+max(max(edge) for edge in cells)
        _, y = keys[0]
        host = Host((2, 0), (3, 0), (4, 1), 0, 4, n+1, compact=True)
        host.wires(list(cells-{keys[0]})+[(y, n)])
        for i in range(n):
            host.pad(i, 1)
        host.split_switch(n, 1, 2)
        checks, after, before, star, seeds = graph_check(host, [host.s], [4], 2)
        key, = host.keys
        dead = base | {j for i, j in cells if i in base}
        assert set(host.ports) & before == {host.ports[i] for i in range(n) if i not in dead}
        assert checks['joint only'] and host.ports[n] in (star-before)-seeds
        assert {v for v in star-before if not key <= v} == {host.ports[n]}
        assert host.ports[marks[0]] not in star
        assert (host.ports[marks[0]] in after-before) == bit
    print('PASS. Local flag and nonlocal query at the same budget on both truth values.')


def stream_test():
    # A K3,3 with three controlled paths. The last path closes a 3-core
    # exactly when no permanent edge is missing.
    for missing in (False, True):
        host = Host((2, 0), (3, 0), (4, 1), 0, 4, 12, compact=True)
        edges = [(u, v) for u in range(3) for v in range(3, 6) if v-u != 3][int(missing):]
        edges += [(u, 6+u%3) for u in range(6)]
        edges += [(u, u+3) for u in range(6, 9)]
        host.wires(edges)
        for i in range(9):
            host.pad(i, 1)
        for i in range(9, 12):
            host.split_switch(i, 1, 2)
        for step, (values, info) in enumerate(host.run()):
            live = {x for x in values if values[x] >= 4}
            positive = step == 3 and not missing
            if step:
                assert info == (2, True)
                key = host.keys[step-1]
                promoted = {x for x in live-previous if not key <= x}
                wanted = {host.ports[8+step]}
                if positive:
                    wanted.update(host.ports[:9])
                assert promoted == wanted
            assert (host.ports[0] in live) == positive
            previous = live
    print('PASS. Controlled paths, one mandatory promotion per negative step.')


def feedback_test():
    from bipartite_gates import incidence
    for bit in (True, False):
        cells, keys, marks, base = incidence([[[1]] if bit else [[]], [[0]]], [1], 3, 3)
        n = 1+max(max(edge) for edge in cells)
        _, y = keys[0]
        host = Host((1, 1), (1, 1), (2, 1), 0, 6, n)
        host.wires(cells-{keys[0]})
        for i, port in enumerate(host.ports):
            # A (3,1) pad gives two units to (2,1).
            host.small.append(host.fill(port, (3, 1)))
            if i != y:
                host.pad(i, 1)
        host.switch(y)
        _, after, before, star, _ = graph_check(host, [(2, 1), (3, 1)], [6, 1], 2)
        key, = host.keys
        # All nonstable columns touch a base row. The old source table
        # is obtained from the wiring, without evaluating any gates.
        dead = base | {j for i, j in cells if i in base}
        old = {host.ports[i] for i in range(n) if i not in dead}
        assert set(host.ports) & before == old
        assert not any(not key <= v for v in star-before)
        assert (host.ports[marks[0]] in after) == bit
        assert any(not key <= v for v in after-before) == bit
    print('PASS. Feedback hits the old-table boundary on both truth values.')


if __name__ == '__main__':
    edited_growth_test()
    query_test()
    stream_test()
    twin_test()
    feedback_test()
    tiny()
    for separate in (False, True):
        for args in [(2, 1, 3), (3, 3, 6), (4, 4, 7)]:
            split(*args, separate)
        split(3, 3, 6, separate, True)
