"""Recompute exact typed levels, independently of the product proof."""
from collections import Counter, defaultdict
from itertools import product
from random import Random

from check_pair_classes import orbit_table, rows
from frozen_product import Host, plans, unit_rule
from pair_classes import classify
from rooted import expand


def peel(present, triangles, k, *, events=False):
    live = present
    while True:
        supplies = defaultdict(set)
        for tri, receivers in triangles:
            if all(r in live for r in tri):
                for e, w in receivers:
                    supplies[e].add(tri if events else w)
        nxt = {e for e, keys in supplies.items() if len(keys) >= k}
        if nxt == live:
            return live
        live = nxt


def run(table, alphabet, k, matrix, transpose=False):
    host = Host(table, k)
    kind = host.build(matrix, alphabet, transpose)
    if kind in ('empty', 'universal'):
        return kind, 0
    triangles = list(rows(host.edges, table))
    pairs = Counter(e[:2] for e in host.edges)
    assert max(pairs.values()) == 2
    assert all(pairs[e[:2]] == 2 for e in host.edits.values())
    initial = host.edges - set(host.edits.values())
    assert {e[:2] for e in initial} == set(pairs)
    assert len(host.edits) == len(set(host.edits.values()))
    # Each choice of bits represents a prefix. In the distinct-view
    # construction write the first side before testing the second.
    states = {}
    for mask in product((False, True), repeat=len(host.edits)):
        active = frozenset(s for s, on in zip(host.edits, mask) if on)
        present = initial | {host.edits[s] for s in active}
        hit = any((0, i) in active and (1, j) in active for i, j in matrix)
        live = peel(present, triangles, k)
        assert live == peel(present, triangles, k, events=True), (kind, k, active)
        assert host.permanent <= live
        if k >= 2:
            assert (host.probe in live) == hit, (kind, k, active, hit)
            if not hit:
                assert live == host.permanent
        elif kind != 'different':
            assert bool(live) == hit
        for j in {j for i, j in matrix}:
            if k == 1 and transpose and (1, j) in active:
                column = any((0, i) in active and (i, j) in matrix
                             for i in {a for a, b in matrix})
                assert (host.edits[1, j] in live) == column
        states[active] = hit, live
        for name in active:
            x, copies = host.peers[name]
            assert len(copies) == k-1
            def star(a):
                return {(i if a == j else j, t) for i, j, t in present if a in (i, j)}
            for y in copies:
                assert star(x) == star(y)
    checked = 0
    for chosen, (hit, live) in states.items():
        for name in chosen:
            old = chosen - {name}
            old_hit, previous = states[old]
            if old_hit:
                continue
            if kind == 'different' and name[0] == 0 and any(side for side, _ in old):
                continue
            if not (kind == 'different' and transpose):
                assert bool(live - previous - {host.edits[name]}) == hit, (k, kind, chosen, name)
            if k == 1 and transpose and name[0] == 1:
                assert (host.edits[name] in live) == hit
            checked += 1
    return kind, checked


def classifications():
    rng = Random(326)
    for n, codes in ((2, range(64)), (3, rng.sample(range(1 << 18), 2048))):
        for code in codes:
            table = orbit_table(n, code)
            active, _, feedback, _, _ = classify(table)
            mode, params = plans(table, range(n))
            unit, args = unit_rule(table, range(n))
            if not active:
                assert mode == unit == 'empty'
            elif all(len(table.get(r, ())) == 3 for r in product(range(n), repeat=3)):
                assert mode == unit == 'universal'
            else:
                assert (mode in ('strict', 'detour')) == feedback
                assert unit in ('different', 'mixed', 'loop', 'dummy')
                if mode in ('strict', 'detour'):
                    path, cut, z = params
                    assert all(e[1] == f[0] for e, f in zip(path, path[1:]+path[:1]))
                    assert path[cut][1] != z
                    assert not path[-1][3]


if __name__ == '__main__':
    classifications()
    print('PASS. Case selection on all 64 binary rules and 2,048 ternary samples.')
    M = {(0, 0), (0, 1), (1, 1)}
    counts = Counter()
    for code in range(64):
        table = orbit_table(2, code)
        for transpose in (False, True):
            mode, steps = run(table, range(2), 1, M, transpose)
            counts[mode] += steps
    print('PASS. Unit quota first-hit tests and column reads', dict(counts))
    counts.clear()
    for code in range(64):
        table = orbit_table(2, code)
        kind = plans(table, range(2))[0]
        if kind in ('empty', 'universal'):
            continue
        mode, steps = run(table, range(2), 2, M if kind == 'grid' else {(0, 0)})
        counts[mode] += steps
    print('PASS. Quota two first hits with an old probe', dict(counts))
    ternary = expand(2, 3, [((0, 1, 2), {0, 1, 2})])
    mixed = expand(2, 3, [((0, 0, 1), range(3)), ((0, 1, 1), [0]),
                          ((0, 0, 0), range(3)), ((1, 1, 1), range(3))])
    pure = expand(2, 3, [((0, 1, 1), {0}), ((1, 0, 0), {0})])
    for tab, n, expected in [(ternary, 3, 'grid'), (mixed, 2, 'detour'), (pure, 2, 'strict')]:
        mode, steps = run(tab, range(n), 3, M if expected != 'strict' else {(0, 0)})
        assert mode == expected
        print('PASS. Quota three', mode, steps)
