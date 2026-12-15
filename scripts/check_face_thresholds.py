"""Realize support-three minima at (4,6) and (5,7) with a live old port."""
from collections import Counter, defaultdict, deque
from itertools import count, product

from check_face_anchor import maximal
from check_face_branch import subsets
from check_face_history import masks, snapshots
from check_face_shadow import HostFaces


def ordered_faces(arcs):
    # In a transitive subtournament the next point must be an out-neighbor
    # of every point in the prefix. This also handles acyclic orientations.
    adj = defaultdict(set)
    points = set()
    for x, y in arcs:
        adj[x].add(y)
        points.update([x, y])

    def visit(prefix, allowed):
        yield prefix
        for x in allowed:
            yield from visit(prefix | {x}, allowed & adj[x])

    return set(visit(frozenset(), points))


def live(family, r, s):
    rows = {w for w in family if len(w) == s}
    incident = defaultdict(set)
    for w in rows:
        for x in subsets(w, r):
            incident[x].add(w)
    queue = deque(x for x, wires in incident.items() if len(wires) < 3)
    while queue:
        x = queue.popleft()
        for w in list(incident[x]):
            rows.remove(w)
            for y in subsets(w, r):
                incident[y].remove(w)
                if len(incident[y]) == 2:
                    queue.append(y)
    return {x for x, wires in incident.items() if wires}


def test(mode, t, expected, r=4):
    s = r+2
    assert r == 4 or (r == 5 and mode in ("directed", "graph") and t == 0)
    p = min(5, 2+2*t)
    control = frozenset(range(p))
    ids = count(p)
    g = HostFaces(2, s, ids)
    reversed_edges = set()
    if mode == 'directed':
        groups = [tuple(next(ids) for _ in range(3)) for _ in range(2)]
        reversed_edges.update((a, c) for a, b, c in groups)
        choices = [list(subsets(group, 2)) for group in groups]
        if r == 5:
            choices.append([frozenset([next(ids)]) for _ in range(2)])
    else:
        sizes = [[2]*r, [3, 1], [1]][t]
        choices = [[frozenset([next(ids)]) for _ in range(size)] for size in sizes]
    rows = {control.union(*items) for items in product(*choices)}
    for w in rows:
        g.add(w)
        g.backup(control, w)
    incidence = Counter(x for w in rows for x in subsets(w, r))
    assert min((n for x, n in incidence.items() if control <= x), default=3) >= 3
    port = min((x for x in incidence if not control <= x), key=lambda x: (incidence[x], sorted(x)))
    assert 1 <= incidence[port] < 3
    protect = {x for x in incidence if not control <= x and x != port}
    for _ in range(3-incidence[port]):
        w = g.extend(port)
        protect.update(set(subsets(w, r))-{port})
    for x in protect:
        g.block(x, s, 3)
    site = masks(control)
    tables = []
    for step in [0, 1]:
        times = snapshots(g, [site], step)
        if step:
            assert times[0]-prev[0] == {site[0]} and times[1:] == prev[1:]
        family = set()
        for edges in times:
            pairs = [tuple(sorted(e)) for e in edges]
            family.update(ordered_faces({e[::-1] if e in reversed_edges else e for e in pairs}))
        assert max(map(len, family)) == s and port in family
        tables.append((maximal(family), live(family, r, s)))
        prev = times
    (old, low), (new, high) = tables
    assert old <= new and new-old == rows and len(rows) == expected
    assert port not in low and port in high and low <= high
    print(f'PASS. {mode}, r={r}, t={t}, {sum(map(len, prev))} records, births={len(rows)}, '
          'no losses, designated old object promoted.')


if __name__ == '__main__':
    test('graph', 0, 16)
    test('directed', 0, 9)
    test('simultaneous', 1, 3)
    test('simultaneous', 2, 1)
    test('directed', 0, 18, r=5)
    test('graph', 0, 32, r=5)
