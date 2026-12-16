"""Rebuild both physical snapshots from records or arcs and peel them from scratch."""
from collections import Counter
from itertools import combinations, product

from check_face_anchor import faces, maximal
from check_face_branch import subsets
from check_face_shadow import cliques
from check_face_thresholds import live


def subsets_up_to(points, m):
    return {row for j in range(m + 1) for row in subsets(points, j)}


def downsets(n):
    families = [{frozenset()}]
    for size in range(1, n + 1):
        for row in subsets(range(n), size):
            families += [f | {row} for f in families if all(row - {x} in f for x in row)]
    return families


def active(family, m, d, k):
    # Simultaneous row deletions here, queue-based object peeling on the host.
    rows = {r for r in family if len(r) == m}
    while rows:
        freq = Counter(y for r in rows for y in subsets(r, d))
        good = {r for r in rows if all(freq[y] >= k for y in subsets(r, d))}
        if good == rows:
            break
        rows = good
    return rows


def choose(family, m, d, k):
    def stars():
        for a in sorted(family, key=lambda w: (len(w), sorted(w))):
            cut = {w for w in family if w | a in family}
            rows = active(cut, m, d, k)
            if rows:
                assert maximal(cut) == {w for w in maximal(family) if a <= w}
                yield cut, rows
    cut, rows = min(stars(), key=lambda pair: len(maximal(pair[0])))
    freq = Counter(x for w in rows for x in subsets(w, d + 1))
    x = min(freq, key=freq.get)
    delta = freq[x]
    assert 0 < delta < k
    return cut, x, (k + delta - 1) // delta


def replay(n, family, d, k, p, arcs=None):
    m = max(map(len, family))
    s = m + p
    cut, x, b = choose(family, m, d, k)
    parts = [range(n, n + b)]
    for _ in range(p - 1):
        start = parts[-1].stop
        parts.append(range(start, start + k))
    points = range(parts[-1].stop)
    assert len(points) <= n + p * k
    e = frozenset(t[0] for t in parts)
    target = x | (e - {n})
    if arcs is None:
        records = {t for t in subsets(points, p) if t.intersection(range(n)) in cut
                   and all(len(t.intersection(part)) <= 1 for part in parts)}
        assert e in records
        short = subsets_up_to(points, p - 1)

        def snapshot(add):
            levels = cliques(records if add else records - {e}, p, s)
            assert not levels[s + 1]
            return short.union(*levels.values())
    else:
        assert p == 2
        edges = {(i, j) for i, j in arcs if {i, j} in cut}
        for part in parts:
            edges.update((i, j) for i in range(part.start) if {i} in cut or i >= n for j in part)
        edit = (n, n + b)
        assert edit in edges

        def snapshot(add):
            return faces(points, edges if add else edges - {edit})

    old, new = snapshot(False), snapshot(True)
    assert old == {w for w in new if not e <= w}
    assert max(map(len, new)) == s
    assert {w - e for w in new if e <= w} == cut
    assert maximal(old) <= maximal(new)
    assert maximal(new) - maximal(old) == {w | e for w in maximal(cut)}
    assert target in old and len(target) == p + d
    assert target not in live(old, p + d, s, k) and target in live(new, p + d, s, k)
    return len(maximal(cut)), b


def run():
    tally = Counter()
    families = downsets(4)
    assert len(families) == 167
    for f in families:
        m = max(map(len, f))
        width = max((len(w) for w in subsets_up_to(range(4), 4) - f
                     if all(w - {x} in f for x in w)), default=0)
        for d, k in product(range(m), (2, 3)):
            if not active(f, m, d, k):
                continue
            for p in range(max(2, width), 5):
                births, _ = replay(4, f, d, k, p)
                tally[p] += 1
                tally["pruned"] += births < len(maximal(f))
    pairs = list(combinations(range(4), 2))
    for flags in product(range(3), repeat=len(pairs)):
        arcs = {e if flag == 1 else e[::-1] for e, flag in zip(pairs, flags) if flag}
        f = faces(range(4), arcs)
        m = max(map(len, f))
        for d, k in product(range(m), (2, 3)):
            if active(f, m, d, k):
                replay(4, f, d, k, 2, arcs)
                tally["arc"] += 1
    assert replay(4, subsets_up_to(range(4), 2), 0, 2, 3) == (3, 2)
    # A triangle-free cycle with a pendant edge and a short, isolated facet.
    f = subsets_up_to(range(6), 1) | {frozenset(t) for t in [(0, 1), (1, 2), (2, 3), (3, 0), (0, 4)]}
    assert len(active(f, 2, 1, 2)) == 4 and replay(6, f, 1, 2, 2) == (6, 2)
    print("PASS. Uniform edits by arity", {p: tally[p] for p in [2, 3, 4]},
          "pruned", tally["pruned"], "arc edits", tally["arc"], "plus two targeted cases.")


if __name__ == "__main__":
    run()
