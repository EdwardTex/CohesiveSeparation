"""Two-layer SAT reduction. Check both the interval delta and event profiles."""
from collections import Counter, defaultdict
from itertools import combinations, product

from check_caps import labels, triangle_motifs
from check_time_clique import sharp_stream, truth
from time_clique import delta

EDIT = (0, 1, 1)


def instance(r, formula):
    # x,y,shield,dummy, then literals and real clauses.
    end = 4+2*r
    n = end+len(formula)
    forbidden = {(0, 2), (1, 3)} | {(a, a+1) for a in range(4, end, 2)}
    forbidden.update((4+i, end+j) for j, c in enumerate(formula) for i in c)
    rows = {(a, b, t) for a, b in combinations(range(n), 2) for t in range(2)
            if (a, b) not in forbidden and not (a == 1 and b >= end and t == 1)}
    expected = set()
    for bits in product(range(2), repeat=r):
        literals = {2*i+b for i, b in enumerate(bits)}
        sheet = frozenset({0, 1} | {4+i for i in literals})
        expected.add(('+', (sheet, 0, 1)))
        if all(literals & clause for clause in formula):
            expected.add(('-', (sheet, 0, 0)))
    return n, rows-{EDIT}, expected


def core(rows, d, k):
    live = rows
    while True:
        counts = Counter((x, s) for a, b, t in live for x in (a, b)
                         for s in range(t-d, t+d+1))
        keep = {e for e in live if all(counts[x, e[2]] >= k for x in e[:2])}
        if keep == live:
            return keep
        live = keep


def triangles(rows, d):
    adj = defaultdict(list)
    for e in rows:
        adj[e[:2]].append(e)
    for triple in triangle_motifs(adj):
        for a, b, c in product(*(adj[p] for p in triple)):
            if max(a[2], b[2], c[2]) - min(a[2], b[2], c[2]) <= d:
                yield {a, b, c}


def frozen(n, H, w, g, rows, edit, expected):
    k = max(H*H*(n-2), H*(n-1))
    m = n
    data = set(rows)
    for x, y, t in sorted(rows):
        data.update((a, b, t) for a, b in combinations([x, y, *range(m, m+k)], 2))
        m += k
    for d in range(H):
        for snap in (data, data | {edit}):
            assert data <= core(snap, d, k+1) and not core(snap, d, k+2)
            truss = labels(snap, triangles(snap, d))
            assert all(truss[e] == k for e in data)
    changes = list(delta(m, H, w, g, data, edit))
    assert len(changes) == len(expected) and set(changes) == expected


def main():
    count = 0
    for r in (1, 2):
        clauses = [{i for i in range(2*r) if mask >> i & 1} for mask in range(1 << (2*r))]
        for length in range(3):
            for formula in product(clauses, repeat=length):
                n, rows, expected = instance(r, formula)
                changes = list(delta(n, 2, 1, 1, rows, EDIT))
                assert len(changes) == len(expected) and set(changes) == expected
                old = truth(n, 2, 1, 1, rows)
                new = truth(n, 2, 1, 1, rows | {EDIT})
                assert expected == {('+', s) for s in new-old} | {('-', s) for s in old-new}
                count += 1
    for formula in ([{0}], [set()]):
        n, rows, expected = instance(1, formula)
        frozen(n, 2, 1, 1, rows, EDIT, expected)
    for w, g in ((1, 1), (2, 1), (2, 2)):
        args = sharp_stream(w, g)
        frozen(*args, set(delta(*args)))
    print(f'PASS. {count} two-layer formulas, 2 padded SAT and 3 padded sharp examples.')


if __name__ == '__main__':
    main()
