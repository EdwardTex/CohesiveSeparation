"""Second directed lift. Build oriented template edges, including before the switch."""
from itertools import product
from check_caps import labels, triangle_motifs
from check_hub_truss import Host, profiles, edge_delta
from check_one_birth import edge


def build(host, c, f):
    layer = {x: 0 if x < 3 else 1 if x in host.rows else 2 for x in set().union(*host.edges)}
    arcs = set()
    serial = iter(range(host.next_id, 10**8))
    m = max(c, f, 3)//2+1

    def guard(u, v):
        groups = [[next(serial) for _ in range(m)] for _ in range(7)]
        groups[0][0], groups[1][0] = u, v
        for i in range(7):
            for step in [1, 2, 4]:
                arcs.update(product(groups[i], groups[(i+step) % 7]))

    for x, y in host.edges:
        forward = (layer[y]-layer[x]) % 3 == 1 if c >= 2 else layer[x] < layer[y]
        u, v = (x, y) if forward else (y, x)
        arcs.add((u, v))
        for _ in range(c-2 if c >= 2 else c):
            z = next(serial)
            guard(v, z)
            guard(z, u)
        for _ in range(f if c >= 2 else f-2):
            z = next(serial)
            guard(u, z)
            guard(z, v)
    edges = {edge(*e) for e in arcs}
    assert len(edges) == len(arcs)
    return arcs, edges, m


def check(c, f):
    host = Host([[]])
    key, = host.switch
    arcs, edges, m = build(host, c, f)
    private = edges-host.edges
    tests = [(c, f), (max(c-1, 0), f), (c, max(f-1, 0)), (c+1, f), (c, f+1),
             (2*m, 3*m), (2*m+1, 0), (0, 3*m+1)]
    for on in [False, True]:
        omitted = set() if on else {key}
        current = host.edges-omitted
        truss = labels(current, triangle_motifs(current))
        table, (_, trans) = profiles(edges-omitted, arcs, tests)
        assert table[2*m, 3*m] == private
        assert not table[2*m+1, 0] and not table[0, 3*m+1]
        for (a, b), result in table.items():
            for e, t in truss.items():
                needed = (a-c+2 if c >= 2 else b-f+2)
                assert (e in result) == (a <= c and b <= f and needed <= t)
        assert bool(table[c, f] & current) == on
        if on:
            assert edge_delta(old, trans, key) == f
        old = trans


if __name__ == '__main__':
    for c, f in [(2, 1), (1, 2), (3, 2), (0, 3), (2, 0)]:
        check(c, f)
    print('PASS. Five cycle and flow pairs. Checked physical templates and switch triangles.')
