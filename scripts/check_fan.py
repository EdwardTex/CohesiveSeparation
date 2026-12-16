"""Simultaneous transfer certificate, physical switch and small regression families."""
from itertools import combinations, combinations_with_replacement, product

from blend import peel, relations, subsets
from check_quiet import keyed
from check_rank_switch import simplex_layers
from fan import compile_loss, locked, predict, terminal
from five_certificate import E, X, state


def check_gate():
    ids = iter([0, 1, 4, 5, 6, 7])
    edit, B, top, side, post, awake = terminal(2, 3, lambda n: [next(ids) for _ in range(n)])
    old = post-{edit}
    wire = {frozenset([i, -1]): 1 for i in (2, 3)}
    faces, groups, pairs = relations(post, 5, wire)
    pre = {s for s, g in faces.items() if g <= old}
    assert edit == E and len(old) == 25 and len(awake) == 21
    assert pre == {top-{i} for i in E} | {side}
    assert set(faces)-pre == {B, top-{5}} and all(locked(E, s, pre) for s in set(faces)-pre)
    assert set().union(*(faces[s] for s in pre)) == old
    # Enumerate maximal complete sets directly from records.
    def maximal(data):
        full = {s for r in range(9) for s in subsets(X, r) if set(subsets(s, 5)) <= data}
        return {s for s in full if not any(s < y for y in full)}

    a, b = maximal(old), maximal(post)
    assert b-a == {top} and a-b == {top-{i} for i in E}
    low, high = simplex_layers(pre, 5), simplex_layers(faces, 5)
    assert all(low[e] == 1 and high[e] == 2 for e in subsets(top, 5) if e != E)
    for edit_on, read in product([False, True], repeat=2):
        # Compute the first round on simplex families separately from record peeling.
        pool = set(faces) if edit_on else pre
        available = (post if edit_on else old) | (set(wire) if read else set())
        first = {s for s in pool if all(any(f in available and g in available
                                            for f, g, _ in pairs[e]) for e in faces[s])}
        expected = {top-{4}, side} | (set(faces)-pre if edit_on else set())
        assert first == (expected if read else set())
        live = peel(post if edit_on else old, groups, pairs, 1, wire if read else {})
        assert live == (awake if read and edit_on else set())
    assert any({2, 3} <= e for e in awake)
    print("PASS. Two completions, one maximal birth, five losses, four physical states.")


def regression():
    # Eight points. Each i in E can use any nonempty collection of outside
    # pairs for its old backup simplices. Order rows up to a permutation of E.
    # Optionally add a side simplex, and vary a permanent pair payment.
    choices = list(subsets(X-E, 2))
    rows = [c for r in range(1, 4) for c in combinations(choices, r)]
    all_records = set(subsets(X, 5))
    contacts = {frozenset([x, -1]): 1 for x in X}
    faces, groups, pairs = relations(all_records, 5, contacts)
    count, covered = 0, set()
    for layout in combinations_with_replacement(rows, 5):
        blocks = [E-{i} | pair for i, row in enumerate(layout) for pair in row]
        base = set().union(*(faces[s] for s in blocks))
        for data in (base, base | faces[X-{0, 1}]):
            before = {s for s, g in faces.items() if g <= data}
            births = {s for s, g in faces.items() if E in g and g <= data | {E}}
            if len(births) < 2 or any(locked(E, s, before) for s in births):
                continue
            for pair in ((), (0, 1), (3, 5), (5, 6)):
                fixed = {frozenset([x, -1]): 1 for x in pair}
                pre = peel(data, groups, pairs, 1, fixed)
                post = peel(data | {E}, groups, pairs, 1, fixed)
                bit, cap, table = predict(pre, E, births, before, fixed)
                assert bit == (E in post)
                assert cap == min(3, len(post-pre-{E}))
                assert table == (post if cap < 3 else None)
                covered.add((len(births), cap))
                count += 1
    assert {n for n, _ in covered} == {2, 3}
    print("PASS.", count, "multiple-completion comparisons, (completions, cap)", sorted(covered))


def main():
    stats = [state(i, simultaneous=True) for i in range(3)]
    assert stats == [(246, 6891, 0, 0), (65, 1732, 0, 0), (37, 1211, 133, 42)]
    print("Transfer tests including other new witnesses", stats)
    check_gate()
    regression()
    keyed(5, compiler=compile_loss)


if __name__ == '__main__':
    main()
