"""Recompute every small certificate and test all update orders of a circuit."""
from itertools import combinations

from blend import relations, peel, subsets
from check_keyed import greatest
from check_rank_switch import profiles
from five import compile_keyed, decide, old_blocks
from five_certificate import A, B, E, verify


def powers(s):
    return [x for i in range(len(s)+1) for x in subsets(s, i)]


def cuts(signal, data, faces):
    # The lower cover omits the optional side simplex. Its private points
    # go in the first upper round, followed by the remaining vertices.
    domain = set(faces)-{B}
    expected = {2: [16, 12], 3: [25, 19], 4: [20, 24]} if signal else {
        2: [4, 12], 3: [6, 19], 4: [5, 24]}
    pre = set(old_blocks(False))
    cover = set().union(*(faces[s] for s in pre))
    assert pre <= domain
    for r, limit in [(2, (9, 3)), (3, (5, 2)), (4, (2, 1))]:
        lower = [profiles(g, r) for g in (cover, pre)]
        safe = set(lower[0])
        assert set(subsets(B, r)) <= safe
        assert tuple(min(c[x] for x in safe) for c in lower) == limit
        all_faces = set(profiles(data, r))
        dead, rounds = set(), []
        while True:
            upper = [profiles(g, r, dead) for g in (data | {E}, set(faces))]
            drop = {x for x in all_faces-dead if all(c[x] <= b for c, b in zip(upper, limit))}
            assert drop
            rounds.append(len(drop))
            if any(x <= E for x in drop):
                break
            dead |= drop
        assert rounds == expected[r]
        print("Signal" if signal else "Probe", r, rounds)


def local(signal):
    blocks = old_blocks(signal)
    data = set().union(*(set(subsets(s, 5)) for s in blocks))
    port = (0, 4) if signal else (2, 3)
    fixed = {frozenset([i, 11]): 1 for i in port}
    faces, groups, pairs = relations(data | {E}, 5, fixed)
    assert set(faces) == {*blocks, B} and E not in data and groups[E] == [faces[B]]
    assert all(any(len(groups[x]) == 1 for x in g) for g in faces.values())
    assert all(any(e <= s for s in blocks) for e in subsets(E, 4))
    assert all(not all(h in faces for h in subsets(g, 6))
               for g in subsets(set().union(*blocks), 7))
    cuts(signal, data, faces)
    for pay in (False, True):
        active = fixed if pay else {}
        before = peel(data, groups, pairs, 1, active)
        after = peel(data | {E}, groups, pairs, 1, active)
        if signal:
            assert before == faces[A[0]] | faces[A[4]] | faces[blocks[-1]]
            assert after == before | faces[B]
            assert not any(set(port) <= e for e in before)
            assert any(set(port) <= e for e in after)
        elif pay:
            assert len(before) == 21 and after == before | faces[B]
        else:
            assert not before and not after
        print("Pair", port, pay, len(before), len(after))
    # Try every pair payment alone and every pair of payments.
    choices = list(combinations(B, 2))
    for pay in [()] + [(x,) for x in choices] + list(combinations(choices, 2)):
        active = {frozenset([i, 11+j]): 1 for j, pair in enumerate(pay) for i in pair}
        _, g, q = relations(data | {E}, 5, active)
        before = peel(data, g, q, 1, active)
        after = peel(data | {E}, g, q, 1, active)
        bit, changed, table = decide(before, E, B, blocks, active)
        assert bit == (E in after)
        assert changed == bool(after-before-{E})
        assert (table is None) == (len(after-before-{E}) >= 3)
        if table is not None:
            assert table == after


def network():
    system = [
        [(2, [[({0}, set()), ({1}, set())], [(set(), {1})]]),
         (1, [[({2}, {2})]])],
        [(1, [[(set(), {0})]])],
        [],
    ]
    host, objects, echoes = compile_keyed(system, 0, 3, copies=6)
    fixed = host.weights()
    faces, groups, pairs = relations(host.records(host.edits), 5, fixed)
    for x, e in host.edits.items():
        assert groups[e] == [faces[host.births[x]]]
    states = {}
    drops = 0
    for on in powers(host.readers):
        src = greatest(system, {x-1 for x in on if x})
        yes = 0 in on and 0 in src
        live = peel(host.records(on), groups, pairs, 1, fixed)
        states[on] = live
        assert bool(live & host.main[0]) == yes
        assert {i for i, x in enumerate(objects) if host.main[x] <= live} == (
            src if yes else set())
        assert all((host.main[x] <= live) == yes for x in echoes)
        assert len(live & host.main[host.probe]) == 21*yes
        later = peel(host.records(on | {None}), groups, pairs, 1, fixed)
        assert (host.edits[None] in later) == yes
        assert len(later-live-{host.edits[None]}) == 2*yes
        for bit in on:
            old = states[on-{bit}]
            if not yes:
                assert len(live-old-{host.edits[bit]}) == 3
                drops += 1
            elif not old & host.main[0]:
                assert len(live-old) >= 6*len(echoes)
    print("Keyed states", len(states), "false-to-false insertions", drops)


def main():
    verify()
    for signal in [False, True]:
        local(signal)
    network()
    print("PASS. 242 payment layouts, both terminals and all keyed prefixes.")


if __name__ == "__main__":
    main()
