"""Independent temporal clique and edit oracle, and sharp frequency examples."""
from itertools import combinations, product
from random import Random

from time_clique import Timeline, cliques, delta, schedule


def truth(n, H, w, g, contacts):
    all_valid = []
    for r in range(2, n+1):
        for S in combinations(range(n), r):
            for i in range(H-w+1):
                for j in range(i+w-1, H):
                    if all(sum((x, y, t) in contacts for t in range(s, s+w)) >= g
                           for s in range(i, j+2-w) for x, y in combinations(S, 2)):
                        all_valid.append((frozenset(S), i, j))
    return {item for item in all_valid if not any(
        item != (Y, a, b) and item[0] <= Y and a <= item[1] and item[2] <= b
        for Y, a, b in all_valid)}


def check(n, H, w, g, contacts, possible):
    args = n, H, w, g, contacts
    old = truth(*args)
    actual = list(cliques(*args))
    assert len(actual) == len(old) and set(actual) == old, args
    edits = 0
    for add in possible:
        edits += 1
        new = truth(n, H, w, g, contacts | {add})
        D = list(delta(*args, add))
        assert len(D) == len(set(D))
        assert {item for sign, item in D if sign == '+'} == new-old, (args, add)
        assert {item for sign, item in D if sign == '-'} == old-new, (args, add)
        assert len(old-new) <= (3+min(g, w-g+1)) * len(new-old)
    return edits


def sharp_stream(w, g):
    h = min(g, w-g+1)
    # Record indices 1..w-1 depart the windows covering t=w.
    left = [0, 1]*(h-1) + [1]*(g-h) + [0]*(w-g-h+1)
    right = [1, 0]*(h-1) + left[2*(h-1):]
    xy = [1] + left + [0] + right + [1]
    H = len(xy)
    contacts = {(0, 1, i) for i, one in enumerate(xy) if one}
    contacts |= {(x, 2, t) for x in (0, 1) for t in range(H)}
    return 3, H, w, g, contacts, (0, 1, w)


def tight(w, g):
    h = min(g, w-g+1)
    D = list(delta(*sharp_stream(w, g)))
    assert len(D) == h+4 and sum(s == '+' for s, _ in D) == 1, (w, g, D)
    assert len(D) == len(set(D))


def test_schedule():
    total = 0
    for n in range(10):
        for p in range(1, 6):
            if n > p*8:
                continue
            for flags in product((False, True), repeat=n):
                if any(i > p*sum(flags[:i]) for i in range(1, n+1)):
                    continue
                ticks = [i if enabled else None for i, enabled in enumerate(flags)]
                got = list(schedule(lambda: iter(ticks), 3, p))
                assert sorted(got) == [x for x in ticks if x is not None]
                total += 1
    return total


def main():
    edits = 0
    records = [(a, b, t) for a, b in combinations(range(3), 2) for t in range(3)]
    for flags in product((0, 1), repeat=len(records)):
        contacts = {e for e, b in zip(records, flags) if b}
        for w in range(1, 4):
            for g in range(1, w+1):
                edits += check(3, 3, w, g, contacts, set(records)-contacts)
    rng = Random(19)
    for _ in range(300):
        n, H = rng.randrange(3, 7), rng.randrange(2, 7)
        w = rng.randint(1, H)
        g = rng.randint(1, w)
        rows = [(a, b, t) for a, b in combinations(range(n), 2) for t in range(H)]
        rng.shuffle(rows)
        contacts = set(rows[1:rng.randint(1, len(rows))])
        edits += check(n, H, w, g, contacts, [rows[0]])
    for w in range(1, 13):
        for g in range(1, w+1):
            tight(w, g)
    H = 10**35
    assert list(cliques(2, H, 3, 1, {(0, 1, H-3)})) == [(frozenset({0, 1}), H-5, H-1)]
    print(f"PASS. {edits} temporal insertions, 78 sharp examples, {test_schedule()} schedules.")


if __name__ == '__main__':
    main()
