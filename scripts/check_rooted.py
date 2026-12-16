"""Compare receiver rules, residual recursion and physical p-record hosts."""
from collections import defaultdict
from itertools import combinations, product
from math import comb
from random import Random
from rooted import Host, classify, expand, reduce_rows, fixpoint, single_change


def peel(edges, rows, quota):
    live = set(edges)
    while True:
        scores = defaultdict(int)
        for face, takes in rows:
            if face <= live:
                for e in takes:
                    scores[e] += 1
        keep = {x for x in live if scores[x] >= quota}
        if keep == live:
            return live
        live = keep


def check_pins():
    rng = Random(173)
    for _ in range(2000):
        old = []
        for j in range(10):
            f = set(rng.sample(range(7), 3))
            old.append((f, {x for x in f if rng.randrange(2)}))
        f = {7, *rng.sample(range(7), 2)}
        t = {x for x in f if rng.randrange(2)}
        before = peel(range(7), old, 1)
        after = peel(range(8), old+[(f, t)], 1)
        assert before == fixpoint(reduce_rows(old))
        assert after-before == single_change(old, f, t)


def check_tables():
    # Any choice of a subset of the colour classes for each binary triangle.
    hist = defaultdict(int)
    for masks in product(range(2), range(4), range(4), range(2)):
        rows = []
        for ones, mask in enumerate(masks):
            c = (1,)*ones+(0,)*(3-ones)
            a = {j for j in range(3) if mask >> (c[j] if ones < 3 else 0) & 1}
            rows.append((c, a))
        full = expand(2, 3, rows)
        assert len(full) == 8
        types, level, single = classify(rows)
        hist[level, single] += 1
        # A physical tripartite host realizes every productive colour.
        g = Host(2, 3, 1, 'minority')
        e = g.put((0, 1), 0)
        g.serial = 2
        g.reserved.add(e)
        g.guards()
        ts = list(physical(g, full)[0])
        live = peel(g.types, ts, 1)
        assert {g.types[e] for e in live} == types
        assert live == fixpoint(reduce_rows(ts))
    assert hist == {('AC0', 'AC0'): 56, ('NL', 'NL'): 4, ('P', 'AC0'): 4}
    return dict(hist)


def physical(g, lookup):
    """Enumerate via the 2-shadow, then check every required physical subface."""
    nxt = defaultdict(set)
    for e in g.types:
        for i, j in combinations(e, 2):
            nxt[i].add(j)
    rows, facets = [], defaultdict(int)

    def grow(vs, candidates):
        for v in candidates:
            z = vs+(v,)
            if any(e+(v,) not in g.types for e in combinations(vs, g.p-1)):
                continue
            if len(z) < g.s:
                grow(z, candidates & nxt[v])
                continue
            assert not any(all(e+(w,) in g.types for e in combinations(z, g.p-1))
                           for w in candidates & nxt[v])
            f = list(combinations(z, g.p))
            a = lookup.get(tuple(g.types[e] for e in f), ())
            rows.append((frozenset(f), frozenset(f[i] for i in a)))
            for b in combinations(z, g.s-1):
                facets[b] += 1

    grow((), set(nxt).union(*nxt.values()))
    return rows, facets


def binary(p, s, mode):
    n = comb(s, p)
    return expand(p, s, [((c,)+(1-c,)*(n-1), [0] if mode == 'minority' else range(1, n))
                         for c in (0, 1)])


def check_host(g, edit, probe, expected, births, peers=(), lookup=None):
    rows, facets = physical(g, lookup or binary(g.p, g.s, g.policy))
    if peers:
        for u in peers:
            x = max(edit)
            assert {e for e in g.types if u in e} == {
                tuple(sorted(u if i == x else i for i in e)) for e in g.types if x in e}
    new = [r for r in rows if edit in r[0]]
    assert len(new) == births
    for face, _ in new:
        vertices = set().union(*face)
        for v in edit:
            assert facets[tuple(sorted(vertices-{v}))] >= 2
    old = set(g.types)-{edit}
    before = peel(old, rows, g.quota)
    after = peel(g.types, rows, g.quota)
    assert probe not in before and (probe in after) == expected
    assert bool((after & old)-before) == expected
    if not expected:
        for level in {1, g.quota-1, g.quota+1}-{0}:
            assert peel(old, rows, level) == peel(g.types, rows, level)-{edit}


def network(p, s, mode, hit, single=False, quota=1, t=0):
    g = Host(p, s, quota, mode)
    a, b = [g.put(g.fresh(p), 0) for _ in range(2)]
    g.pad(a, quota-1)
    g.pad(b, quota-1)
    edit = g.wire(a, b, 'one' if single else 'two', t)
    if hit:
        g.wire(b, a)
    g.shadows(edit)
    g.guards()
    peers = g.copy(max(edit), t)
    check_host(g, edit, a, hit, quota if single else quota+1, peers)


def conjunction(bits):
    g = Host(2, 3, 1, 'minority')
    control, output = [g.put(g.fresh(2), 0) for _ in range(2)]
    edit = g.wire(control, output, 'two')
    v, = g.fresh(1)
    children = [g.put((i, v), 1) for i in output]
    g.tile(output, children, output+(v,), 1)
    for enabled, child in zip(bits, children):
        if enabled:
            g.wire(child, control)
    g.shadows(edit)
    g.guards()
    check_host(g, edit, output, all(bits), 2)


def joint_cycle():
    # The joint rule and the branching rules occur in different patterns.
    table = [((0, 0, 1), {0, 1}), ((1, 2, 2), {0}), ((2, 0, 0), {0})]
    table.extend(((j,)*3, set(range(3))) for j in range(3))
    assert classify(table) == ({0, 1, 2}, 'P', 'P')
    lookup = expand(2, 3, table)
    for hit in (True, False):
        g = Host(2, 3, 1, 'joint')
        ring = g.fresh(9)
        for i, v in enumerate(ring):
            a, b = (i+1) % 9, (i+2) % 9
            g.put((v, a), i % 3)
            extra = g.put((v, b), 0 if i % 3 == 0 else a % 3)
            g.tiles.append(tuple(sorted((v, a, b))))
            if i % 3 and (hit or i != 1):
                w, = g.fresh(1)
                for u in extra:
                    g.put((u, w), a % 3)
        edit = (0, 2)
        g.shadows(edit)
        check_host(g, edit, (0, 1), hit, 1, lookup=lookup)



if __name__ == '__main__':
    check_pins()
    joint_cycle()
    print("PASS. 2 joint cycles, 2,000 pin tests and 64 binary triangle tables", check_tables())
    for hit in (False, True):
        for p, s in [(2, 3), (3, 4), (2, 4)]:
            network(p, s, 'majority', hit, single=True)
            network(p, s, 'minority', hit)
        for k in (2, 3):
            for t in range(k):
                network(2, 3, 'minority', hit, quota=k, t=t)
                network(2, 3, 'majority', hit, single=True, quota=k, t=t)
    for bits in product((0, 1), repeat=2):
        conjunction(bits)
    print("PASS. 32 wire hosts and 4 feedback circuits, including births and zero losses.")
