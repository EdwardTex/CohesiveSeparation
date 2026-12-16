"""Recompute the nine-point certificate with actual records and intersections."""
from itertools import product

from blend import peel, relations, subsets
from check_quiet import keyed, sample
from check_rank_switch import profiles, simplex_layers
from quiet import six_completion


def check_cut(X, E, B, old, simplices, r, lower, expected):
    domain = set(subsets(X, r))
    safe = set(profiles(simplices, r))
    assert set(subsets(B, r)) <= safe
    assert len(domain-safe) == (9 if r == 5 else 0)
    for g, bound in zip((old, simplices), lower):
        counts = profiles(g, r, domain-safe)
        assert min(counts[x] for x in safe) >= bound
    dead = set()
    for size in expected:
        scores = [profiles(g, r, dead) for g in (old | {E}, simplices | {B})]
        drop = {x for x in domain-dead if all(c[x] <= k for c, k in zip(scores, lower))}
        assert len(drop) == size
        dead |= drop
    assert any(x <= E for x in drop)
    print(r, len(safe), lower, expected)


def main():
    site = sample(6)
    E, B, F, G, copies, pts = site
    X = B | F | G
    old = six_completion(site).union(*(set(subsets(s, 6)) for s in [F, G, *copies]))
    assert X == set(range(9)) and pts == list(range(7))
    assert len(old) == 60 and E not in old
    fixed = {frozenset([i, -1]): 1 for i in pts[:2]}
    faces, groups, pairs = relations(old | {E}, 6, fixed)
    before = set(faces)-{B}
    assert before == {F, G, *copies, X-{1, 2}, X-{1, 3}}
    assert groups[E] == [faces[B]]
    assert all(any(len(groups[e]) == 1 for e in g) for g in faces.values())
    assert not any(all(t in faces for t in subsets(s, 7)) for s in subsets(X, 8))
    plain = set().union(*(faces[s] for s in before))
    assert old-plain == {X-{0, i, 6} for i in (1, 2, 3)}
    assert all(not groups.get(e) for e in old-plain)
    for edit, paid in product((False, True), repeat=2):
        live = peel(old | ({E} if edit else set()), groups, pairs, 1, fixed if paid else {})
        expected = faces[B] | faces[F] | faces[G] if edit and paid else set()
        assert live == expected
    assert len(faces[B] | faces[F] | faces[G]) == 21
    check_cut(X, E, B, old, before, 2, (20, 4), [3, 30])
    check_cut(X, E, B, old, before, 3, (10, 2), [9, 29])
    check_cut(X, E, B, old, before, 4, (4, 1), [9, 41, 71])
    check_cut(X, E, B, old, before, 5, (2, 1), [57, 58])
    # Remove the three records. Counting only six-point witnesses detects the edit.
    pre, post = (simplex_layers(g, 4) for g in (plain, plain | {E}))
    assert {(v, post[x]) for x, v in pre.items() if v != post[x]} == {(3, 4)}
    print("PASS. One birth, four terminal states, four cuts, rank-four ablation.")
    keyed(6)


if __name__ == '__main__':
    main()
