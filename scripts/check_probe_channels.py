"""Physical checks of the distinct threshold constructions."""
from collections import defaultdict, deque
from itertools import combinations, count, product

from causes import cone_input, edge
from check_caps import labels, triangle_motifs
from check_causes import dnf
from check_parts import truss
from check_time_events import edge_core as direct_event_core

M = 2
TERMS = [[1, 2], [3]]


def ring(ids, terms, x, shared=None):
    rows = [r+[[0]] for r in dnf(M, terms)]
    cells, cols, probe = cone_input(rows, range(1, M+1))
    loc = {-1: x}
    if shared is not None:
        loc.update(zip(cols, shared))
    for j in sorted(set().union(*cells)-loc.keys()):
        loc[j] = next(ids)
    return ({(loc[u], loc[v]) for u, v in cells}, [loc[j] for j in cols],
            set(loc.values()), loc[probe])


def yes(mask, terms):
    return any(mask & t == t for t in terms)


def edge_core(events, radius, threshold):
    # Events of the same date at one vertex have identical local counts.
    star = defaultdict(list)
    dates = set(events.values())
    for e, t in events.items():
        for v in e:
            star[v, t].append(e)
    near = {t: [u for u in dates if abs(t-u) <= radius] for t in dates}
    needed = {(x, t): sum(len(star.get((x, u), ())) for u in near[t])
              for x, t in star}
    bad = deque(e for z, c in needed.items() if c < threshold for e in star[z])
    live = set(events)
    while bad:
        e = bad.popleft()
        if e not in live:
            continue
        live.remove(e)
        for x in e:
            for t in near[events[e]]:
                key = x, t
                if key in needed:
                    needed[key] -= 1
                    if needed[key] == threshold-1:
                        bad.extend(star[key])
    return live


def compare_event_counts():
    pairs = list(combinations(range(4), 2))
    for stamps in product(range(3), repeat=len(pairs)):
        events = dict(zip(pairs, stamps))
        for d, k in product(range(3), range(1, 5)):
            assert edge_core(events, d, k) == direct_event_core(events, d, k)


def time_host():
    ids = count()
    x, y = next(ids), [next(ids) for _ in range(M)]
    keys = [edge(x, v) for v in y]
    events = {}
    # A permanent bipartite reservoir per date. Each attachment has its own z.
    def supply(date, cap):
        rows = [next(ids) for _ in range(cap)]
        cols = [next(ids) for _ in range(cap)]
        events.update({edge(i, j): date for i, j in product(rows, cols)})

        def add(v, k, n):
            for _ in range(n):
                z = next(ids)
                events[edge(v, z)] = 0
                for j in cols[:k-1]:
                    events[edge(z, j)] = date
        return add

    for v in [x]+y:
        supply(0, 6)(v, 6, 6)
    for d, terms in enumerate(TERMS, 1):
        k = 6+d
        add = supply(d, k)
        cells, _, nodes, _ = ring(ids, terms, x, y)
        events.update({edge(u, v): 0 for u, v in cells})
        for v in nodes:
            add(v, k, k if v == x else k-3)
        for v in [x]+y:
            add(v, k-1, k-1)
    assert not set(keys) & events.keys()
    for d, k in product(range(3), range(1, 10)):
        old = edge_core(events, d, k)
        for mask in (1, 2, 3):
            batch = {e: 0 for i, e in enumerate(keys) if mask >> i & 1}
            current = edge_core(events | batch, d, k) & events.keys()
            assert old <= current
            assert (current != old) == (d > 0 and k == 6+d and yes(mask, TERMS[d-1]))
    print('Event host:', len(events), 'initial events')


def support_host(channels=TERMS, marker=False):
    ids = count()
    x, y = next(ids), [next(ids) for _ in range(M)]
    keys = [edge(x, v) for v in y]
    logic, fixed, probes = {}, set(), []

    def tip(a, b):
        w = next(ids)
        fixed.update([edge(a, w), edge(b, w)])

    for j, terms in enumerate(channels):
        cells, z, nodes, probe = ring(ids, terms, x)
        h = next(ids)
        probes.append(edge(h, probe))
        fixed.update(edge(a, b) for a, b in cells)
        fixed.add(edge(h, x))
        for v in nodes-{x}:
            logic[edge(v, h)] = j
        for a, b in zip(y, z):
            logic[edge(x, b)] = j
            fixed.add(edge(a, b))
            tip(x, b)
    for e, j in logic.items():
        for _ in range(j):
            tip(*e)
    height = 3 + len(channels)
    if marker:
        clique = [x, y[1], next(ids), next(ids), next(ids)]
        fixed.update({edge(u, v) for u, v in combinations(clique, 2)} - {keys[1]})
    for e in keys:
        for _ in range(height):
            tip(*e)
    base = set(logic)
    for a, b in fixed:
        parts = [[a], [b], []]
        for side in parts:
            side.extend(next(ids) for _ in range(height-len(side)))
        for left, right in combinations(parts, 2):
            base.update(edge(u, v) for u, v in product(left, right))
    assert not fixed & logic.keys() and not set(keys) & base
    old = labels(base, triangle_motifs(base))
    rows = []
    for mask in range(4):
        on = {e for i, e in enumerate(keys) if mask >> i & 1}
        new = labels(base | on, triangle_motifs(base | on)) if on else old
        if marker:
            # Enumerate all five-cliques by common forward neighbors.
            adj = defaultdict(set)
            for u, v in base | on:
                adj[u].add(v)

            def extend(prefix, candidates):
                if len(prefix) == 5:
                    yield prefix
                elif len(prefix) + len(candidates) >= 5:
                    for v in candidates:
                        yield from extend(prefix + (v,), candidates & adj[v])

            found = list(extend((), {v for e in base | on for v in e}))
            assert found == ([tuple(clique)] if mask & 2 else [])
        rows.append(tuple(any(old[e] < k <= new[e] for e in base)
                          for k in range(3, 3 + len(channels))))
        assert all(old[e] == new[e] == height for e in base-set(logic))
        assert all(new[e] == height for e in on)
        for j, terms in enumerate(channels):
            assert (new[probes[j]] > old[probes[j]]) == yes(mask, terms)
            delta = {(old[e], new[e]) for e, i in logic.items() if i == j and old[e] != new[e]}
            assert delta == ({(2+j, 3+j)} if yes(mask, terms) else set())
    print('Triangle host:', len(base), 'initial edges')
    return rows


def three_parts():
    colors, base, keys = [], set(), []

    def v(c):
        colors.append(c)
        return len(colors)-1

    def protect(f):
        parts = [[] for _ in range(3)]
        for x in f:
            parts[colors[x]].append(x)
        for j, side in enumerate(parts):
            side.extend(v(j) for _ in range(4-len(side)))
        for left, right in combinations(parts, 2):
            base.update(edge(x, y) for x, y in product(left, right))

    rows = [{2, 4}, {2, 3}, {3, 4}]
    for sets in rows:
        a, b = v(0), v(1)
        keys.append((a, b))
        for j in sets:
            z = v(2)
            base.update([(a, z), (b, z)])
            for _ in range(j-1):
                u, w = v(0), v(1)
                for f in [(b, u), (z, u), (a, w), (z, w)]:
                    protect(f)
    zero = truss(colors, base)
    for mask in range(8):
        active = truss(colors, base | {e for i, e in enumerate(keys) if mask >> i & 1})
        changed = set()
        for t in product(range(1, 6), repeat=3):
            if active(t) & base != zero(t):
                changed.add(t)
        levels = {j for i, sets in enumerate(rows) if mask >> i & 1 for j in sets}
        wanted = {t for j in levels for t in ((j, 1, 1), (1, j, 1))}
        assert wanted <= changed
        assert all(max(u, v) in levels for u, v, _ in changed)


if __name__ == '__main__':
    compare_event_counts()
    three_parts()
    time_host()
    support_host()
    print('PASS. All masks at three-part, event and triangle probes.')
