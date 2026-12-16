"""Independent oracles for the insertion-only support-two data structure."""

from collections import Counter
from itertools import product
from random import Random

from bitruss_stream import TwoLayer, mul
from check_biboundary import concepts
from check_bipartite import delta
from check_caps import butterflies, labels


def audit(ds):
    # Compare with the physical graph, bypassing all maintained neighbors.
    for side, cells, n in ((ds.row, ds.cells, ds.n),
                           (ds.col, {(j, i) for i, j in ds.cells}, ds.m)):
        rows = [set() for _ in range(n)]
        for i, j in cells:
            rows[i].add(j)
        for i, j in product(range(n), repeat=2):
            w = rows[i] & rows[j]
            assert side.lookup(i, j) == (min(3, len(w)), next(iter(w)) if len(w) == 1 else None)
        for i, j in product(side.heavy, repeat=2):
            if i != j:
                w = set(side.base_row[i]) & set(side.base_row[j])
                assert side.common[i, j] == len(w) and side.sums[i, j] == sum(w)


def step(ds, key):
    old = labels(ds.cells, butterflies(ds.cells))
    bit = ds.insert(*key)
    new = labels(ds.cells, butterflies(ds.cells))
    assert bit == any(old[e] < 2 <= new[e] for e in old), (ds.cells, key)
    changed = {e for e in old if old[e] < 2 <= new[e]}
    assert len(changed) <= 1 and ds.changes == changed
    assert ds.live == {e for e in new if new[e] >= 2}
    assert ds.contains(*key) == (new[key] >= 2)
    assert ds.stats['arms charged'] <= 2*sum(map(len, ds.new_row))
    audit(ds)
    return bit


def exhaust():
    # All initial graphs with a hole at (0,0), modulo permutations.
    n, key = 4, (0, 0)
    rest = list(product(range(n), repeat=2))[1:]
    out = Counter()
    for mask in range(1 << len(rest)):
        cells = {e for i, e in enumerate(rest) if mask >> i & 1}
        before, after = concepts(cells, n), concepts(cells | {key}, n)
        b = len(after-before)
        if b <= 3 and before <= after:
            ds = TwoLayer(n, n, cells, 24, 2, 2, birth_limit=b)
            out[b, step(ds, key)] += 1
            if b <= 2:
                assert not ds.stats['terminal scans']
    print('PASS.', sum(out.values()), 'permitted 4x4 edits', sorted(out.items()))


def streams():
    rng = Random(974)
    bits, stats = Counter(), Counter()
    for test in range(100):
        n, m = rng.randrange(6, 12), rng.randrange(6, 12)
        prob = rng.uniform(0.05, 0.5)
        pool = list(product(range(n), range(m)))
        cells = {e for e in pool if rng.random() <= prob}
        ds = TwoLayer(n, m, cells, n+m+n*m, 2+test%4, 2 if test%3 else 4)
        audit(ds)
        for _ in range(32):
            rng.shuffle(pool)
            for key in pool:
                if key not in ds.cells:
                    b, l = delta(ds.cells | {key}, key)
                    if b <= 3 and l == 0:
                        bits[b, step(ds, key)] += 1
                        break
            else:
                break
        stats.update(ds.stats)
    assert all(stats[k] for k in ['late hits', 'omitted', 'patches', 'active'])
    assert stats['epochs'] > 100
    print('PASS.', sum(bits.values()), 'random stream edits', sorted(bits.items()))
    print('Branch counters', dict(stats))


def nested():
    # A fixed row receives columns in increasing index order. Three pivot
    # profiles are reached by using columns 0,1,2 as the first witnesses.
    # Spare rows copy each prefix, a private duplicate of each column
    # supplies the other backup. All insertions have at most three births.
    n, m = 12, 16
    cells = set()
    for i, start in enumerate([0, 1, 2]):
        for j in range(start, 8):
            cells.update([(i, j), (i, 8+j)])
    for j in range(8):
        for k in range(j):
            cells.update([(3+j, k), (3+j, 8+k)])
    ds = TwoLayer(n, m, cells, n+m+n*m, 3, 2)
    for j in range(8):
        key = (11, j)
        b, l = delta(ds.cells | {key}, key)
        assert b <= 3 and not l
        step(ds, key)
    assert ds.stats["depth"] == 3
    print('PASS. Nested stream', dict(ds.stats))


def terminal():
    # A positive answer needs the lone column returned by a row lookup.
    # Its two hits are beyond the first two samples. Force an epoch reset
    # between the arm insertion and the probe in both orientations.
    for flip, positive in product((False, True), repeat=2):
        cells = {(i, j) for i in (0, 5) for j in (1, 2, 3)}
        cells |= {(i, j) for i in (1, 2, 3) for j in (0, 4)}
        cells.update([(4, 3), (4, 5), (5, 5), (1, 5), (2, 5), (3, 5)])
        if positive:
            cells.add((3, 3))
        if flip:
            cells = {(j, i) for i, j in cells}
        ds = TwoLayer(6, 6, cells, 48, 1, 2)
        for key in ((0, 4) if flip else (4, 0), (0, 0)):
            b, l = delta(ds.cells | {key}, key)
            assert b <= 3 and not l
            step(ds, key)
        assert ds.contains(0, 0) == positive
        assert ds.stats['terminal scans'] and ds.stats['arms charged'] == 1
    print('PASS. Both terminal scan directions, both outcomes across rebuilds.')


def short_promise():
    # Large endpoints. The second edit would trigger a history scan
    # in the general algorithm, and has an empty cross.
    cells = set(product((0, 1), (1, 2, 3))) | set(product((2, 3, 4), (0, 4)))
    cells |= set(product((6,), (1, 2, 3)))
    cells |= {(1, 5), (1, 6), (5, 5), (5, 6)}
    # Backup column 6 for 5 must avoid row 0. Row 1 covers the enlarged T.
    ds = TwoLayer(7, 7, cells, 70, 2, 2, birth_limit=2)
    for key in ((0, 5), (0, 0)):
        assert delta(ds.cells | {key}, key) == (2, 0)
        step(ds, key)
    assert not ds.contains(0, 0) and ds.contains(0, 5)
    assert not ds.stats['terminal scans']
    print('PASS. Two births, no terminal scan.')


def multiply():
    rng = Random(23)
    for n in (1, 2, 4, 8, 16):
        a, b = [[[rng.randrange(2) for _ in range(n)] for _ in range(n)] for _ in range(2)]
        assert mul(a, b) == [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


if __name__ == '__main__':
    multiply()
    short_promise()
    terminal()
    nested()
    streams()
    exhaust()
