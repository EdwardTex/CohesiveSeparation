"""Exhaust small packet transitions and evaluate indexed profile programs."""
from itertools import combinations, count, product
from collections import Counter
from check_parts import edge, subsets, core, truss
from probe_program import Program


def layers(edges):
    live = set(range(5))
    result = []
    for k in range(1, 5):
        while True:
            counts = Counter(v for e in edges if live.issuperset(e) for v in e)
            nxt = {v for v in live if counts[v] >= k}
            if live == nxt:
                break
            live = nxt
        result.append(live)
    return result


def changes(before, after):
    return {k for k, (x, y) in enumerate(zip(before, after), 1) if y-x}


def scalar(records):
    tables = {frozenset(s): layers(s) for s in subsets(records)}
    count = 0
    for g, before in tables.items():
        left = records-g
        color = {e: 1+sum(s.issuperset(e) for s in before) for e in left}
        forced = set()
        for c in set(color.values()):
            batch = {e for e in left if color[e] == c}
            if changes(before, tables[g | batch]):
                forced.add(c)
        single = set()
        for s in subsets(left):
            levels = changes(before, tables[g | s])
            multiplicity = Counter(color[e] for e in s)
            slots = {j for c, r in multiplicity.items() for j in range(c, c+r)}
            assert levels <= slots and len(slots) <= len(s)
            count += 1
            if not levels:
                continue
            assert levels & forced
            if all(not changes(before, tables[g | (s-{e})]) for e in s):
                assert levels == {color[e] for e in s} and len(levels) == 1
                single.update(levels)
        assert single == forced
    return count


def compressed(p, demands, mask):
    # Eliminate private boxes by their actual physical contacts, not caps.
    live = set(range(p.count))
    edges = p.raw | {e for i, e in enumerate(p.keys) if mask >> i & 1}
    while True:
        counts = [row[:] for row in p.contacts]
        for x, y in edges:
            if x in live and y in live:
                counts[x][p.colors[y]] += 1
                counts[y][p.colors[x]] += 1
        nxt = {x for x in live if all(j == p.colors[x] or counts[x][j] >= t
                                      for j, t in enumerate(demands))}
        if live == nxt:
            return live
        live = nxt


def verify(p, expected, full=False):
    p.contacts = [[0]*p.p for _ in range(p.count)]
    for x, y in p.edges:
        if x < p.count <= y:
            p.contacts[x][p.colors[y]] += 1
    masks = range(1 << len(p.keys))
    data = [j for pair in p.pairs for j in pair]
    for values in product((1, 2), repeat=len(data)):
        t = [1]*p.p
        for j, v in zip(data, values):
            t[j] = v
        exact = all(t[a]+t[b] == 3 for a, b in p.pairs)
        hits = expected(tuple(t[a]-1 for a, _ in p.pairs)) if exact else set()
        rows = [compressed(p, t, mask) for mask in masks]
        for mask in masks:
            assert rows[0] <= rows[mask]
            assert (rows[mask] != rows[0]) == (mask in hits) == (p.o in rows[mask]-rows[0])
            if full:
                selected = {e for i, e in enumerate(p.keys) if mask >> i & 1}
                actual = core(p.colors, p.edges | selected, t)
                assert {v for v in actual if v < p.count} == rows[mask]
        for j in set(range(p.p))-set(data):
            invalid = t.copy()
            invalid[j] = 2
            assert compressed(p, invalid, 0) == compressed(p, invalid, masks[-1])
    if full:
        colors, cone = p.cone()
        above = truss(colors, cone | set(p.keys))
        for j in range(p.p+1):
            t = [1]*p.p
            if j < p.p:
                t[j] = 3
                assert not core(p.colors, p.edges | set(p.keys), t)
            assert not above(t+[3 if j == p.p else 1])


def physical_alarm(hide_last=False, dependent=True):
    # The last input can be hidden, and its clause can be made tautological.
    from check_caps import labels
    from check_causes import adjacency, clique

    groups = [[1, -1], [2, -2], [3, -3], [1, 2], [-2, 3 if dependent else 2]]
    ids = count()
    x = next(ids)
    parts = [[(next(ids), a) for a in row] for row in groups]
    ys = [part[0][0] for part in parts[:3]]
    keys = {edge(x, y) for y in ys}
    base = {edge(x, v) for part in parts for v, _ in part}-keys
    for left, right in combinations(parts, 2):
        base.update(edge(a, b) for (a, i), (b, j) in product(left, right) if i != -j)
    d = 1+max(map(len, adjacency(base | keys).values()))
    visible = ys[:-1] if hide_last else ys
    targets = {y: d+2*i for i, y in enumerate(visible, 1)}
    permanent = [x, *ys[len(visible):]]
    for i, y in enumerate(visible):
        fixed = sum(edge(y, z) in base for z in ys[i+1:])
        for _ in range(targets[y]-1-fixed):
            v = next(ids)
            permanent.append(v)
            base.add(edge(v, y))
    h = max(targets.values())+3
    for v in permanent:
        left = [v]+[next(ids) for _ in range(h-1)]
        right = [next(ids) for _ in range(h)]
        base.update(edge(a, b) for a, b in product(left, right))
    initial = labels(adjacency(base), (set(e) for e in base))
    rows = {}
    for mask in range(8):
        enabled = {y for i, y in enumerate(ys) if mask >> i & 1}
        now = base | {edge(x, y) for y in enabled}
        adj = adjacency(now)
        table = labels(adj, (set(e) for e in now))
        changed = enabled.intersection(visible)
        assert table == {v: k+(v in changed) for v, k in initial.items()}
        assert all(table[v] == targets[v] for v in changed)
        answer = clique(adj, 6)
        assert answer == bool(mask & 1 or (mask & 6 == 6 if dependent else mask & 2))
        transcript = frozenset(table[v] for v in table if table[v] != initial[v])
        rows.setdefault(transcript, set()).add(answer)
    assert any(len(a) > 1 for a in rows.values()) == (hide_last and dependent)



def alarms():
    # Each optional edge independently announces a distinct new level.
    for m in range(1, 5):
        pairs = set(combinations(range(1, m+1), 2))
        for compatible in subsets(pairs):
            # Direct elimination of all permanent vertices of higher degree.
            for mask in range(1 << m):
                for cutoff in range(1, m+1):
                    live = set(range(1, m+1))
                    while True:
                        nxt = set()
                        for x in live:
                            higher = sum(a == x for a, b in compatible)
                            around = sum(x in e and live.issuperset(e) for e in compatible)
                            value = 2*x-1-higher+around+((mask >> (x-1)) & 1)
                            if value >= 2*cutoff:
                                nxt.add(x)
                        if nxt == live:
                            break
                        live = nxt
                    assert live == {i for i in range(1, m+1)
                                    if i > cutoff or (i == cutoff and mask >> (i-1) & 1)}


if __name__ == '__main__':
    transitions = sum(scalar(set(combinations(range(5), r))) for r in (2, 3))
    alarms()
    physical_alarm()
    p = Program(1, 1, [('in', 0), ('bit', 0, 1), ('and', 0, 1)])
    verify(p, lambda z: {1} if z[0] else set(), True)
    mux = Program(1, 2, [('in', 0), ('in', 1), ('bit', 0, 0), ('bit', 0, 1),
                         ('and', 0, 2), ('and', 1, 3), ('or', 4, 5)])
    verify(mux, lambda z: {1+z[0], 3})
    two = Program(2, 2, [('in', 0), ('in', 1), ('bit', 0, 0), ('bit', 1, 1),
                         ('or', 0, 1), ('and', 2, 3, 4)])
    verify(two, lambda z: {1, 2, 3} if z == (0, 1) else set())
    print('PASS.', transitions, 'packet transitions, singleton bases, alarms and profile programs.')
