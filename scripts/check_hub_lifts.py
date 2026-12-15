"""Re-use one row-column incidence in cores and transversal-tight higher trusses."""
from collections import Counter
from itertools import combinations, product
from check_caps import labels, triangle_motifs
from check_hub_truss import Host, clauses
from check_one_birth import edge, simulate


def full_core(edges):
    return labels(set().union(*edges), [set(e) for e in edges])


def test(program, k):
    d, links, switches = program
    host = Host(clauses(*program))
    start = host.next_id
    template = {edge(b, r) for b, (_, group) in host.columns.items() for r in group}
    key = []
    for _, r in host.switch:
        b, = [b for b, (slot, group) in host.columns.items() if not slot and r in group]
        key.append(edge(b, r))
    logical = set().union(*template)
    for x in sorted(logical):
        for _ in range(k-(3 if x in host.rows else 2)):
            template.add((x, start))
            template.update(product(range(start, start+k), range(start+k, start+2*k)))
            start += 2*k
    base = set().union(*template)
    hubs = list(range(start, start+k))
    component = set(combinations(hubs[1:], 2))
    for step in range(len(switches)+1):
        off = host.off | set(switches[step:])
        source = template-{key[g] for g in off}
        assert not list(triangle_motifs(source))
        core = full_core(source)
        assert set(core.values()) <= {k-1, k}
        assert {i for i, (_, r) in enumerate(host.probe[:len(d)]) if core[r] == k} == simulate(
            d, links, switches, step)
        capped = source | set(product(base, hubs))
        triangles = list(triangle_motifs(capped))
        assert max(Counter(e for t in triangles for e in t).values()) <= k+1
        tight = labels(capped, triangles)
        assert all(t == min(core[x] for x in e if x in base) for e, t in tight.items())
        if step:
            assert sum(key[switches[step-1]] in t for t in triangles) == k
        lifted = capped | component
        assert all(len(set().union(*t) & set(hubs)) > 0 for t in triangle_motifs(lifted))
        levels = labels(lifted, triangle_motifs(lifted))
        assert set(levels.values()) == {k-1, k} or set(levels.values()) == {k}
        for e, t in levels.items():
            assert t == min((core[x] for x in e if x in base), default=k)
        if step:
            add, = lifted-old
            assert add == key[switches[step-1]]
            a, b = add
            common = {z for z in base | set(hubs)
                      if edge(a, z) in old and edge(b, z) in old}
            assert common == set(hubs)
            assert all(any(edge(x, z) in old for z in base) for x in add)
            if not simulate(d, links, switches, step):
                assert all(levels[e] == t for e, t in previous.items())
        old, previous = lifted, levels


if __name__ == '__main__':
    for k in (3, 4, 5):
        for bit in (False, True):
            test(([2, 1, 2, 2, 1], [(0, 1), (1, 2), (1, 3), (2, 4), (3, 0 if bit else 4)],
                  [3, 0, 2]), k)
    print('PASS. Three thresholds, 24 snapshots with both hub graphs, all core and truss labels.')
