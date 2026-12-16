"""Check directed orders, the 18/21/27 separation and products of seven-point blocks."""
from collections import Counter
from itertools import combinations, permutations, product
from math import comb

from check_face_anchor import faces, maximal
from check_face_branch import subsets
from check_face_swaps import directed, extensions, ledger, switch


def paley(start=0):
    return {(start+x, start+(x+d) % 7) for x in range(7) for d in (1, 2, 4)}


def regular():
    # Complete a row at a time, branching on its remaining out-neighbors.
    def fill(x, arcs):
        if x == 7:
            yield frozenset(arcs)
            return
        need = 3-sum(u == x for u, _ in arcs)
        if need < 0:
            return
        for out in combinations(range(x+1, 7), need):
            incident = {(x, y) if y in out else (y, x) for y in range(x+1, 7)}
            yield from fill(x+1, arcs | incident)

    yield from fill(0, set())


def equality():
    labels = {frozenset((p[x], p[y]) for x, y in paley()) for p in permutations(range(7))}
    found = set()
    total = 0
    for arcs in regular():
        total += 1
        family = faces(range(7), arcs)
        if any(len(w) > 3 for w in family):
            continue
        rows = maximal(family)
        assert len(rows) == 21 and {len(w) for w in rows} == {3}
        ext = extensions(rows)
        assert len(ext) == 21 and {len(v) for v in ext.values()} == {3}
        assert Counter(x for w in rows for x in w) == dict.fromkeys(range(7), 9)
        for row in rows:
            x, y, z = sorted(row, key=lambda v: sum((u, v) in arcs for u in row))
            left = {next(iter(w-{x, y})) for w in ext[row-{z}]}
            right = {next(iter(w-{y, z})) for w in ext[row-{x}]}
            assert left.isdisjoint(right) and left | right == set(range(7))-{y}
        found.add(arcs)
    assert total == 2640 and len(found) == 240 and found == labels
    print(f'PASS. {total} regular tournaments, {len(found)} labelled optima in one orbit.')


def cost(m):
    return 21**(m//3) * 3**(m % 3)


def uniform():
    # On at most six points the bound follows by counting four-sets.
    for n in (5, 6):
        assert 3*comb(n, 4)//(n-3) < (8*n+2)//3
    # On four neighbors an outside point must either use no pair or all six.
    pairs = list(subsets(range(4), 2))
    viable = []
    for flags in product(range(2), repeat=6):
        active = [e for e, flag in zip(pairs, flags) if flag]
        if all(v >= 3 for v in Counter(x for e in active for x in e).values()):
            viable.append(len(active))
    assert viable == [0, 6]
    return {e | {x} for e in pairs for x in range(4, 7)}


def checks():
    for k in range(2, 51):
        a, b = k//2, (k+1)//2
        price = k**k * (2*(k+a))**a * (2*(k+b))**b
        assert (3*k*k)**k <= price
        assert (price > (3*k*k)**k) == (k % 2 == 1)
        for h in range(k, 55):
            for i in range(h+1):
                j = h-i
                full = h**h * (2*(h+i))**i * (2*(h+j))**j
                assert price**h <= full**k
                assert (price**h == full**k) == (k == h and abs(i-j) <= 1)
    for i, j in product(range(61), repeat=2):
        assert cost(i+j) <= cost(i)*cost(j)
    assert 21600 < 64*21**2 < 64*8**3
    print('PASS. Integral class sizes for supports 2 through 50 and 3,721 products.')


def blocks(t, tail):
    arcs, points = set(), set()
    for i in range(t+tail):
        start = len(points)
        block = set(range(start, start+(7 if i < t else 3)))
        arcs.update(product(points, block))
        if i < t:
            arcs.update(paley(start))
        points |= block
    family = faces(points, arcs)
    rows = maximal(family)
    m = 3*t+tail
    assert len(rows) == cost(m) and {len(w) for w in rows} == {m}
    for q in range(1, m+1):
        counts = Counter(e for w in rows for e in subsets(w, m-q))
        assert min(counts.values()) >= cost(q)
    assert 21600**m <= (2**m*len(rows))**6
    rev = {(y, x) for x, y in arcs if y < x}
    return rows, rev


def hosts():
    rows = uniform()
    assert len(rows) == 18
    ledger(rows, 3, 2)
    switch('3-uniform', 3, rows, k=3)
    triples, rev = blocks(1, 0)
    directed(triples, paley(), 3)
    snapshots = []
    for q, k in enumerate((3, 9, 21), 1):
        records, edit, counts = switch('oriented', 2, triples, rev, k=k, q=q, part_size=3)
        arcs = {e[::-1] if e in rev else e for e in (tuple(sorted(t)) for t in records)}
        snapshots.append((arcs, edit))
        assert counts == [(2, 3), (6, 9), (18, 27)][q-1]
        if q > 1:
            switch('3-uniform', 3, triples, k=k, q=q, part_size=3)
    assert snapshots[0] == snapshots[1] == snapshots[2]
    assert len(snapshots[0][0]) == 72 and edit == {7, 10}
    print('PASS. Same edit and same oriented snapshots across all three ranks.')
    ordinary = {frozenset(w) for w in product(range(3), range(3, 6), range(6, 9))}
    assert len(ordinary) == 27 and ledger(ordinary, 3, 1)
    switch('ordinary', 2, ordinary, set(), k=3)
    switch('ordinary', 2, ordinary, set(), k=9, q=2, part_size=3)
    complete = {frozenset((i, j, 10)) for i in range(7) for j in range(7, 10)}
    switch('ordinary', 2, complete, set(), k=21, q=3, part_size=7)
    blocks(1, 1)
    blocks(1, 2)
    rows, rev = blocks(2, 0)
    assert len(rows) == 441
    switch('two blocks', 2, rows, rev, k=3)


if __name__ == '__main__':
    equality()
    checks()
    hosts()
