"""Check actual witnesses, cut inequalities and terminal feedback at T=1."""
from collections import Counter
from itertools import product
from math import comb

from blend import logical, peel, relations, subsets, subdivisions
from rank_switch import SwitchHost, promotion


def profiles(groups, r, excluded=()):
    count = Counter()
    for g in groups:
        children = set(subsets(g, r))
        if not children.intersection(excluded):
            count.update(children)
    return count


def check_faces(p, old, edit, birth, faces, groups):
    before = {s for s in faces if edit not in faces[s]}
    assert set(faces)-before == {birth}
    assert set().union(*(faces[s] for s in before)) == old
    # Every simplex is lost at the second threshold, possibly in later rounds.
    for active in (old, old | {edit}):
        live = set(active)
        while live:
            count = Counter(e for g in faces.values() if g <= live for e in g)
            nxt = {e for e in live if count[e] >= 2}
            assert nxt < live
            live = nxt
    assert all(any(s <= f for f in before) for s in subsets(edit, p-1))
    assert groups[edit] == [faces[birth]]


def simplex_layers(simplices, r):
    """Peel r-sets by surviving (p+1)-point cofaces, without using cut bounds."""
    groups = [set(subsets(s, r)) for s in simplices]
    active = set().union(*groups)
    answer = {}
    level = 1
    while active:
        counts = Counter(x for g in groups for x in g)
        drop = {x for x in active if counts[x] < level}
        if not drop:
            level += 1
            continue
        answer.update({x: level-1 for x in drop})
        active -= drop
        groups = [g for g in groups if not g & drop]
    return answer


def changed_pairs(faces, birth):
    old = simplex_layers(set(faces)-{birth}, 2)
    new = simplex_layers(faces, 2)
    return {(value, new[x]) for x, value in old.items() if new[x] != value}


def cuts(host):
    p = host.p
    edit, B, H, U, X, zones, parts, old = host.sites[0]
    faces, groups, pairs = relations(host.records([0]), p, {})
    check_faces(p, host.records([]), edit, B, faces, groups)
    assert not peel(host.records([]), groups, pairs, 1, {})
    after = peel(host.records([0]), groups, pairs, 1, {})
    assert host.main[0] | faces[B] <= after
    predicted = {B, frozenset().union(*host.main[0]), *parts}
    for zone in zones:
        predicted.update(s for s in subsets(zone, p+1) if H <= s)
    assert predicted == set(faces)
    if p < 7:
        assert changed_pairs(faces, B) == {(2, 3)}
        return 0
    for r in range(2, p):
        k = p-r
        center = list(U)[:r]
        if k == 1:
            center.append(min(H & B))
        pivot = frozenset(center)
        assert pivot <= edit
        leaves = {f for s in parts for f in subsets(s, r) if not f <= X}
        if k >= 3:
            leaves.update(f for s in zones for f in subsets(s, r)
                          if not f <= X and not f & H)
            safe = {f for s in zones for f in subsets(s, r)}
            bounds = (comb(k+2, 2)-3, k-1)
        else:
            safe = {f for s in faces if s != B for f in subsets(s, r)}
            bounds = (k+1, 1)
        assert set(subsets(B, r)) <= safe
        for collection, limit in zip((host.records([0]), set(faces)), bounds):
            raw = profiles(collection, r)
            assert all(raw[x] <= limit for x in leaves)
            assert profiles(collection, r, leaves)[pivot] <= limit
            pre = collection-{B, edit}
            floor = profiles(pre, r, raw.keys()-safe)
            assert all(floor[x] >= limit for x in safe)
    return p-2


def feedback(p):
    # z = b AND q, q = z AND (x OR y).
    free = [set(), set(), set(), {1}, set(), set()]
    gates, lines, _ = subdivisions(free, [(0, 0, 2), (0, 1, 1),
                                           (1, 0, 0), (1, 1, 3),
                                           (3, 0, 4), (3, 0, 5)])
    sinks = [2, 4, 5]
    host = SwitchHost(p, gates, lines, sinks)
    fixed = host.weights()
    faces, groups, pairs = relations(host.records(sinks), p, fixed)
    for i in sinks:
        e, B = host.sites[i][:2]
        assert groups[e] == [faces[B]]
    for bits in product((False, True), repeat=3):
        on = {i for i, b in zip(sinks, bits) if b}
        actual = peel(host.records(on), groups, pairs, 1, fixed)
        truth = logical([f | {0, 1} if i in on else f for i, f in enumerate(gates)],
                        lines, range(len(lines)))
        assert (0 in truth) == (bits[0] and any(bits[1:]))
        assert actual-host.extra-{host.sites[y][0] for y in on} == host.expected(
            truth, range(len(lines)), lines)
        if not on:
            assert not actual
    return 8


def main():
    for p in range(5, 10):
        e, B, old, fixed = promotion(p)
        faces, groups, pairs = relations(old | {e}, p, fixed)
        check_faces(p, old, e, B, faces, groups)
        assert changed_pairs(faces, B) == ({(2, 3)} if p == 5 else set())
        before = peel(old, groups, pairs, 1, fixed)
        after = peel(old | {e}, groups, pairs, 1, fixed)
        assert B-{2} in after-before and faces[B] <= after
    count = sum(cuts(SwitchHost(p, [set()], [], [0])) for p in range(6, 10))
    # A failed extension at six is a useful regression case.
    h = SwitchHost(6, [set()], [], [0], guarded=True)
    _, groups, pairs = relations(h.records([]), 6, {})
    assert h.main[0] <= peel(h.records([]), groups, pairs, 1, {})
    runs = sum(feedback(p) for p in (6, 7))
    print(f"PASS. 5 promotions, 4 terminals, {count} face cuts, {runs} feedback states, "
          "guard leakage at six reproduced")


if __name__ == "__main__":
    main()
