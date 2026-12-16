"""Check the mixed support compilation independently of the proof geometry."""
from itertools import combinations, product
from math import comb
from random import Random

from blend import Host, logical, peel, relations, subdivisions, subsets


def clique_floor(p, h):
    # Contacts with the tested record are two different singletons,
    # the partners share exactly one further point.
    return (comb(p, 2)*(h-p)*comb(h-p-1, p-2)*comb(h-2*p+1, p-2))


def sample(p, guarded, free, lines, switches, configs, expand=False):
    h = 10*p if guarded else None
    bound = comb(p, 2)*comb(h-2, p-2)**2 if guarded else 0
    threshold = bound+1
    host = Host(p, free, lines, switches, h)
    fixed = host.weights()
    assert all(clique_floor(p, m) >= threshold for _, _, m in host.cliques)
    actual = host.expand() if expand else None
    full = host.records(switches)
    faces, cofaces, pairs = relations(full, p, fixed)
    assert len(faces) == len(host.main) + (p*len(switches) if guarded else 0)
    if guarded:
        assert all(sum(w for _, _, w in pairs[e]) < threshold for e in host.fillers)
        for i, main in enumerate(host.main):
            points = sorted(frozenset().union(*main))
            for e in main:
                always = sum(set(points[2*j:2*j+2]) <= e for j in free[i]) if i < len(free) else 0
                known = sum(w for f, g, w in pairs[e] if f in fixed and g in fixed)
                assert known == bound + always*comb(h-2, p-2)**2
        assert all(any(not set(host.holes.values()) & group for group in cofaces[e])
                   for e in full-set(host.holes.values()))
    if actual:
        _, physical, partner = relations(full | actual, p, {})
    for on in configs:
        rec = host.records(on)
        alive = logical(free, lines, on)
        target = host.expected(alive, on, lines)
        assert peel(rec, cofaces, pairs, threshold, fixed) == target
        if actual:
            assert peel(rec | actual, physical, partner, threshold, {}) == target | actual
        for i in set(switches)-on:
            hole = host.holes[i]
            new, = [f for f, group in faces.items() if hole in group and group <= rec | {hole}]
            assert new == frozenset().union(*host.main[host.wires+i])
            if guarded:
                assert all(any(group <= rec for group in cofaces[e])
                           for e in subsets(new, p) if e != hole)
    return len(configs)


def cycles():
    # Both demands, either demand, an unsatisfiable demand, returns and feedback.
    lines = [(0, 0, 1), (0, 1, 3), (1, 0, 2), (3, 0, 2)]
    count = 0
    for p in (3, 4, 5):
        for free in ([set(), {1}, {0, 1}, {1}], [{1}, {1}, {1}, {1}]):
            for guarded in (False, True):
                count += sample(p, guarded, free, lines, [0, 1, 2, 3],
                                [{j for j in range(4) if bits >> j & 1} for bits in range(16)],
                                expand=(p == 3 and not guarded))
    return count


def networks():
    rng = Random(116)
    count = 0
    for p in [3, 4]:
        for _ in range(12):
            base = [set(), {1}, {1}, set()]
            arcs = [(rng.randrange(4), rng.randrange(2), rng.randrange(4)) for _ in range(5)]
            net, edges, switches = subdivisions(base, arcs)
            configs = []
            for _ in range(3):
                enabled = {i for i in range(5) if rng.randrange(2)}
                on = set(range(len(edges)))-{w for i, w in enumerate(switches) if i not in enabled}
                assert logical(base, arcs, enabled) == logical(net, edges, on) & set(range(4))
                configs.append(on)
            count += sample(p, True, net, edges, switches, configs)
    return count


def control():
    # Output is (x AND y) OR z. True leaves request the root.
    count = 0
    for x, y, z in product(range(2), repeat=3):
        free = [{1}, {1}, set(), {1}, {1}, {1}]
        lines = [(0, 0, 1), (1, 0, 2), (1, 0, 5), (2, 0, 3), (2, 1, 4)]
        lines += [(3+i, 0, 0) for i, bit in enumerate((x, y, z)) if bit]
        net, edges, ids = subdivisions(free, lines)
        on = set(range(len(edges)))
        off = on-{ids[0]}
        assert not logical(net, edges, off)
        assert (0 in logical(net, edges, on)) == bool(x*y or z)
        count += sample(3, True, net, edges, [ids[0]], [off, on])
    return count


def keyed():
    from check_keyed import compile_system, greatest
    from blend import compile_gates

    system = [
        [(2, [[({0}, set()), ({1}, set())], [(set(), {1})]]),
         (1, [[({2}, {2})]])],
        [(1, [[(set(), {0})]])],
        [],
    ]
    demands, links, controls, objects = compile_system(system, 0, 3)
    free, lines, switches = compile_gates(demands, links, controls)
    sets = []
    for flags in product([False, True], repeat=4):
        live = greatest(system, {i for i in range(3) if flags[i+1]})
        on = set(range(len(lines)))-{e for e, b in zip(switches, flags) if not b}
        logical_state = logical(free, lines, on)
        yes = flags[0] and 0 in live
        assert bool(logical_state) == yes
        assert {i for i, x in enumerate(objects) if x in logical_state} == (live if yes else set())
        sets.append(on)
    return sample(3, True, free, lines, switches, sets)


def patches():
    """All coincidences of the old extensions and every relevant record trace."""
    count = hits = 0
    for p in (3, 4):
        base = frozenset(range(p+1))
        for witnesses in product(range(p+1, 2*p+1), repeat=p):
            records = set()
            for i, t in enumerate(witnesses):
                records.update(subsets((base-{i}) | {t}, p))
            _, s, q = relations(records, p, {})
            assert peel(records, s, q, 1, {}) == records
            count += 1
            for e in subsets(range(3*p-1), p):
                if len(e & base) < 2:
                    continue
                assert any(e & f and e & g and f & g and not e & f & g
                           for f, g in combinations(records, 2))
                hits += 1
    return count, hits


def unit_updates():
    # Test actual before/after greatest sets, including overlapping new simplices.
    rng = Random(870)
    cases = changed = many = 0
    for p in [3, 4]:
        points = set(range(p+4))
        all_edges = set(subsets(points, p))
        _, cofaces, pairs = relations(all_edges, p, {})
        for _ in range(180):
            e = frozenset(rng.sample(sorted(points), p))
            old = {f for f in sorted(all_edges, key=sorted) if f != e and rng.random() < 0.65}
            for z in sorted(points-e):
                if rng.randrange(2):
                    for x in sorted(e):
                        backup = (e-{x}) | {z, rng.choice(sorted(points-e-{z}))}
                        old.update(subsets(backup, p))
            new = old | {e}
            live = [q for q in cofaces[e] if q <= new]
            if not all(any(q <= old for q in cofaces[f]) for t in live for f in t-{e}):
                continue
            before = peel(old, cofaces, pairs, 1, {})
            after = peel(new, cofaces, pairs, 1, {})
            assert after == (before | {e} if live else before)
            cases += 1
            changed += bool(live)
            many += len(live) > 1
    assert cases > changed > many > 0
    return cases, changed, many


if __name__ == '__main__':
    print('PASS. Port cases', cycles(), 'network snapshots', networks(), 'feedback snapshots', control(),
          'keyed snapshots', keyed(), 'patches and traces', patches(),
          'unit updates with hits and multiple simplices', unit_updates())
