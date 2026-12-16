"""Check the physical event constructions without assuming a link or a role table."""
from collections import Counter
from itertools import combinations, product
from time_keys import Tiles, event, peel, ports, rows


def check_ports():
    checked = 0
    n = 4
    for mask in range(64):
        arcs = [a for i, a in enumerate(combinations(range(n), 2)) if mask >> i & 1]
        if any(max(Counter(e[i] for e in arcs).values(), default=0) > 2 for i in (0, 1)):
            continue
        seen = {0}
        for v, w in arcs:
            if v in seen:
                seen.add(w)
        hit = n-1 in seen
        for (d, strict), count in product([(1, False), (3, False), (2, True), (4, True)], (2, 3)):
            graph, expected, edit, probe = ports(n, arcs+[(n-1, 0)], d, strict, count)
            assert max(Counter(e[:2] for e in graph).values()) <= 2
            assert {e[2] for e in graph} <= {0, 1, d if strict else d+1}
            actual = list(rows(graph, d, strict))
            assert {tri for tri, _ in actual if any(e[0] == 0 for e in tri)} == expected
            for active in (False, True):
                edges = graph if active else graph-{edit}
                live = peel(edges, actual, [2], [int])
                assert (probe in live) == (active and hit)
                if not active:
                    assert not any(e[0] == 0 for e in live)
                    if count == 2:
                        assert not live
                if not hit:
                    assert not live
            checked += 1
    # Two disjoint parallel paths through a DAG. The feedback arc is absent.
    arcs = [(0, 1), (0, 2), (1, 3), (2, 3), (3, 0)]
    for strict in (True, False):
        g, _, z, p = ports(4, arcs, 2, strict)
        ts = list(rows(g, 2, strict))
        # Keep both apices identical.
        g -= {z, event(1, *z[1:])}
        assert p in peel(g, ts, [2], [None])
        assert not peel(g, ts, [2], [int])
    return checked


def star(graph, v, signed):
    return {(a if b == v else b, t, bit ^ int(not signed and b == v))
            for a, b, t, bit in graph if v in (a, b)}


def matrix(signed, red, low, repeated):
    g = Tiles(signed, max(2, low))
    left = [g.node(0) for _ in range(2+repeated)]
    right = [g.node(1) for _ in range(2+repeated)]
    hub, permanent = [g.node(2) for _ in range(2)]
    pairs = [(left, right), (right, [permanent]), ([permanent], left),
             (right, [hub]), ([hub], left)]
    changes, skeleton = [], set()
    for us, vs in pairs:
        bit = red if us[0] in left else 0
        for u, v in product(us, vs):
            e = g.edge(u, v, bit)
            skeleton.add(e)
            if hub in (u, v) and (left[0] in (u, v) or right[0] in (u, v)):
                changes.append(e)
        for _ in range(low):
            g.guard(us, vs, bit, 1-red)
    assert len(g.edges) == len({e[:2] for e in g.edges})
    triangles = list(rows(g.edges, 2, True, signed))
    assert len(triangles) == len(list(rows(g.edges, 2, False, signed)))
    for us in (left, right):
        assert all(star(g.edges, u, signed) == star(g.edges, us[0], signed) for u in us)
    assert not list(rows(g.edges, 1, False, signed))
    tags = {a[-1]: a[1] for a in (left, right)}
    keys = [None, None]
    if repeated:
        keys[red] = lambda v: tags.get(v, v)
    for a, b in product(range(4), range(low+2)):
        needs = [a, b] if red == 0 else [b, a]
        old = None
        for i in range(3):
            snap = g.edges-set(changes[i:])
            live = peel(snap, triangles, needs, keys)
            if old is not None and i == 1:
                assert old == live-set(changes[:1])
            if a == 2 and b == low:
                assert live & skeleton == (skeleton if i == 2 else set())
                assert g.edges-skeleton <= live
            old = live


def check_padding():
    # A row, its peer, a column and a hub. Insert row-hub then column-hub.
    base = {(0, 2, 0), (1, 2, 0), (1, 3, 1)}
    edits = [(0, 3, 1), (2, 3, 2)]
    size = 6
    new = iter(range(4, 10000))
    pads = set()
    for group, time in product([[0, 1], [2], [3]], range(3)):
        l = group+[next(new) for _ in range(size-len(group))]
        r = [next(new) for _ in range(size)]
        pads.update((u, v, time) for u, v in product(l, r))
    old = {}
    for i in range(3):
        snapshot = base | pads | set(edits[:i])
        for d in range(3):
            for k in (size, size+1):
                live = snapshot
                while live:
                    count = Counter((v, t) for u, w, s in live for v in (u, w)
                                    for t in range(3) if abs(s-t) <= d)
                    reduced = {(u, v, s) for u, v, s in live if min(count[u, s], count[v, s]) >= k}
                    if reduced == live:
                        break
                    live = reduced
                assert live == (snapshot if k == size else set())
        for width in (1, 2):
            intervals = {}
            for t in range(4-width):
                pairs = {(u, v) for u, v, s in snapshot if t <= s < t+width}
                assert not list(rows({event(u, v, 0) for u, v in pairs}, 0))
                for uv in pairs:
                    intervals.setdefault(uv, []).append(t)
            if i:
                assert len(intervals) == len(old[width])+1
                assert all(intervals[k] == val for k, val in old[width].items())
            old[width] = intervals


def check_chain(types, allowed, seed):
    """Check representatives against the physical Truss on two identical stars."""
    from random import Random
    from time_keys import compressed_core
    rng = Random(seed)
    for _ in range(8):
        spokes = {(v, a) for v in range(2, 8) for a in types if rng.randrange(4)}
        bases = {(v, w, a) for v in range(2, 5) for w in range(5, 8) for a in types
                 if rng.randrange(2)}
        graph = {event(x, v, a) for x in (0, 1) for v, a in spokes} | {
            event(v, w, a) for v, w, a in bases}
        ts = [(tri, role) for tri, role in rows(graph, 2)
              if tuple(sorted(e[2] for e in tri)) in allowed]
        live = peel(graph, ts, [2], [int])
        assert compressed_core(types, allowed, spokes, bases) == {
            (v, a) for x, v, a, _ in live if x == 0}



def check_tables():
    from itertools import combinations_with_replacement
    from time_keys import classify, typed_ports
    types = range(3)
    triples = list(combinations_with_replacement(types, 3))
    forks = 0
    for bits in range(1 << len(triples)):
        allowed = {t for i, t in enumerate(triples) if bits >> i & 1}
        fork = classify(types, allowed)
        # Independent component test including isolated symbols.
        view = {a: {bc for bc in product(types, repeat=2)
                    if tuple(sorted((a, *bc))) in allowed} for a in types}
        connected = {(i, i) for i in types} | {(i, j) for t in allowed for i, j in product(t, t)}
        for k in types:
            connected |= {(i, j) for i, j in product(types, repeat=2)
                          if (i, k) in connected and (k, j) in connected}
        chain = all(view[i] <= view[j] or view[j] <= view[i] for i, j in connected)
        assert chain == (fork is None)
        if chain:
            check_chain(types, allowed, bits)
            continue
        forks += 1
        for hit in (False, True):
            arcs = [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)]
            if hit:
                arcs.append((2, 3))
            g, z, p = typed_ports(6, arcs+[(5, 0)], fork)
            assert max(Counter(e[:2] for e in g).values()) <= 2
            ts = [(tri, role) for tri, role in rows(g, 2)
                  if tuple(sorted(e[2] for e in tri)) in allowed]
            assert not peel(g-{z}, ts, [2], [int])
            live = peel(g, ts, [2], [int])
            assert bool(live) == hit == (p in live)
    assert forks == 937
    return forks



if __name__ == "__main__":
    print(f"1024 tables, {check_tables()} non-chains on both networks, 696 representative checks.")
    total = check_ports()
    tests = list(product((False, True), range(2), (1, 3), (0, 1)))
    for args in tests:
        matrix(*args)
    check_padding()
    print(f"PASS. {total} temporal networks, 2 diamonds, {len(tests)} role matrices, "
          "3 padded snapshots with all critical radii and two window widths.")
