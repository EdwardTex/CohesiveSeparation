"""An event edits one time. Compare distinct vertex faces to a masked graph."""
from itertools import count

from check_face_branch import peel, subsets
from check_face_shadow import HostFaces, cliques
from check_hub_truss import Host


def masks(key):
    points = sorted(key)
    out = [frozenset(points[i:i+2]) for i in range(0, len(points)-1, 2)]
    if len(points) % 2:
        out.append(frozenset([points[0], points[-1]]))
    return out


def snapshots(g, sites, opened):
    times = len(sites[0])
    assert all(len(site) == times for site in sites)
    return [g.records - {site[t] for i, site in enumerate(sites) if t or i >= opened}
            for t in range(times)]


def check(g, sites, r, probe, expected):
    keys = [frozenset.union(*site) for site in sites]
    g.guard(r, keys)
    graph = g.layers([])
    tables = {}
    for step in range(len(keys)+1):
        times = snapshots(g, sites, step)
        layers = [cliques(edges, 2, g.s) for edges in times]
        active = {j: set.union(*(layer[j] for layer in layers)) for j in graph}
        for j, faces in graph.items():
            assert active[j] == {w for w in faces if not any(k <= w for k in keys[step:])}
        if step:
            assert times[1:] == previous[1:]
            pair = sites[step-1][0]
            assert times[0]-previous[0] == {pair} and previous[0] < times[0]
            assert all(pair in t for t in previous[1:])
            new = active[g.s] - before[g.s]
            assert len(new) == expected
            for w in new:
                for x in keys[step-1]:
                    assert any(w-{x} < old for old in before[g.s])
            assert all(any(z <= w for w in new) for j in graph for z in active[j]-before[j])
        for j, rows in active.items():
            for i in range(1, j):
                label, _ = peel(rows, i)
                if step:
                    old = tables[i, j]
                    domain = before[i] if i > 1 else {frozenset([v]) for v in set.union(set(), *g.records)}
                    gains = {x for x in domain if label.get(x, 0) != old.get(x, 0)}
                    fires = (i, j) == (r, g.s) and step == len(keys)
                    assert bool(gains) == fires, (i, j, step, len(gains))
                    if fires:
                        assert probe in gains and label[probe] == 2
                tables[i, j] = label
        previous, before = times, active
    return sum(map(len, times))


def two_gates():
    # Two mutually dependent gates. Disable one triangle per gate
    # using the hub spoke at time zero and a row-column pair at time one.
    h = Host([[[1]], [[0]]])
    g = HostFaces(2, 3, count(h.next_id))
    g.records.update(map(frozenset, h.edges))
    sites = []
    for edge in map(frozenset, h.switch):
        row, = edge-{2}
        triangle = next(w for w in g.layers([])[3] if edge <= w)
        sites.append([edge, triangle-{2}])
        assert row in sites[-1][1]
    return check(g, sites, 2, frozenset(h.probe[0]), 1)


def wired(r, t):
    # q=1, k=2. An enabled terminal and a chain of r one-point exchanges.
    p = min(r+1, 2+2*t)
    g = HostFaces(2, r+1, count())
    probe = frozenset(next(g.ids) for _ in range(r))
    current = probe
    rows = []
    wire = {probe}
    for v in sorted(probe):
        w = g.extend(current)
        rows.append(w)
        current = w-{v}
        wire.add(current)
    for w in rows:
        for x in set(subsets(w, r))-wire:
            g.block(x, r+1, 2)
    base = g.extend(probe)
    for y in subsets(base, r):
        if y != probe:
            g.block(y, r+1, 2)
    # The port fixes one point of each binary part and all but one anchor.
    fixed = sorted(current)
    e = frozenset(fixed[:p-1]+[next(g.ids)])
    candidates = [e]
    for x in fixed[p-1:]:
        y = next(g.ids)
        candidates = [z | {a} for z in candidates for a in (x, y)]
    for w in candidates:
        g.add(w)
        g.backup(e, w)
    for x in {y for w in candidates for y in subsets(w, r) if not e <= y}-{current}:
        g.block(x, r+1, 2)
    site = masks(e)
    assert len(site) == t+1
    return check(g, [site], r, probe, 2**(r+1-p))


def certificates():
    # All pairs of old times on four points in which the edited edge occurs,
    # and all possible final snapshots. Each absence has a two-point proof.
    vertices = range(4)
    e = frozenset([0, 1])
    pairs = sorted(set(subsets(vertices, 2))-{e}, key=sorted)
    graphs = [{e} | {p for j, p in enumerate(pairs) if bits >> j & 1}
              for bits in range(1 << len(pairs))]
    families = [set.union(*cliques(g, 2, 4).values()) for g in graphs]
    cases = 0
    for a, f in zip(graphs, families):
        for b, h in zip(graphs, families):
            old = f | h
            for layer in families:
                for w in layer-old:
                    if e <= w:
                        x = next(y for y in subsets(w, 2) if y not in a)
                        y = next(y for y in subsets(w, 2) if y not in b)
                        pin = e | x | y
                        assert pin <= w and all(not pin <= z for z in old)
                        cases += 1
    return cases


if __name__ == '__main__':
    print('PASS.', certificates(), 'new rows in all 32768 three-time histories on four points.')
    print('PASS.', two_gates(), 'events with two interdependent one-birth controls.')
    for rank, history in [(2, 1), (3, 1), (4, 1), (4, 2)]:
        print('PASS.', wired(rank, history), 'events with relay at rank', rank, 'history', history)
