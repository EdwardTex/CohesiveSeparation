"""Check multi-demand descent and old-graph pinning by independent peeling."""
from functools import lru_cache
from itertools import combinations, product
from math import comb, prod

from check_faces import families, maxima


def shape(x):
    return sum(i < 2 for i in x), sum(i >= 2 for i in x)


def capacity(f, r, s):
    return prod(comb(a-b, t-b) for a, b, t in zip(shape(f), r, s))


def peel(objects, channels, demands, pins=frozenset()):
    live = set(objects)
    while True:
        keep = set(pins)
        for x in live-pins:
            if all(sum(x in group and group <= live for group in channel) >= k
                   for channel, k in zip(channels, demands)):
                keep.add(x)
        if keep == live:
            return live
        live = keep


def inspect(faces, e, r, shapes, k):
    old = {f for f in faces if not e <= f}
    born = maxima(faces)-maxima(old)
    active = [i for i in range(2) if any(r[i] < s[i] for s in shapes)]
    threshold = 2+min(r[i]-shape(e)[i] for i in active)
    obj = {f for f in faces if shape(f) == r}
    pre = obj & old
    visible = [w for w in faces-old if shape(w) in shapes]
    if not visible:
        return None
    sep = all(any(e <= x <= w and all(not x <= f or w <= f for f in born)
                  for x in obj) for w in visible)
    assert sep or len(born) >= threshold
    if not sep:
        return None

    def channels(p):
        return [[{x for x in obj if x <= w} for w in p if shape(w) == s] for s in shapes]

    pins = {x for f in born for x in obj if x <= f and
            all(capacity(f, r, s) >= t for s, t in zip(shapes, k))}
    original = channels(old)
    before = peel(pre, original, k)
    after = peel(obj, channels(faces), k)
    assert after-pre == pins-pre
    assert after & pre == peel(pre, original, k, pins & pre)
    assert bool((after & pre)-before) == bool((pins & pre)-before)
    strong = all(any(f-{v} <= u and all(a <= b for a, b in zip(shape(f), shape(u)))
                     for u in old) for f in born for v in e)
    if strong:
        assert after & pre == before
    return int(strong), len((after & pre)-before), len((after & pre) - (before | pins))


def rectangles():
    # Explicitly enumerate all rectangles, independent of the endpoint formula.
    shapes = [(2, 2), (2, 3), (3, 2), (1, 2)]
    grid = list(product(range(3), repeat=2))
    choices = [tuple(combinations(range(3), i)) for i in range(4)]
    blocks = {(a, b): [set(product(rows, cols)) for rows in choices[a] for cols in choices[b]]
              for a, b in product(range(1, 4), repeat=2)}

    @lru_cache(None)
    def levels(graph):
        channels = [[w for w in blocks[s] if w <= graph] for s in shapes]
        return {k: peel(graph, channels, k)
                for k in product(range(5), range(3), range(3), range(3))}

    edits = flags = 0
    for bits in range(1 << len(grid)):
        old = frozenset(z for i, z in enumerate(grid) if bits >> i & 1)
        for x, y in set(grid)-old:
            new = old | {(x, y)}
            containing = [w for group in blocks.values() for w in group
                          if (x, y) in w and w <= new]
            if sum(not any(w < v for v in containing) for w in containing) != 1:
                continue
            edits += 1
            a = sum(j == y for _, j in old)
            b = sum(i == x for i, _ in old)
            both = {(i, j) for i, j in old if i == x or j == y}
            c = tuple(comb(a, u-1)*comb(b, v-1) for u, v in shapes)
            changed = False
            for k, before in levels(old).items():
                after = levels(new)[k]
                fits = all(i <= j for i, j in zip(k, c))
                assert ((x, y) in after) == fits
                gain = bool((after & old)-before)
                assert gain == (fits and not both <= before)
                changed |= gain
            assert changed == (not both <= levels(old)[c])
            flags += changed
    assert edits and flags
    print('PASS.', edits, 'single-birth bipartite edits with four demands,', flags, 'full flags.')


def main():
    tests = strong = changes = outside = 0
    for faces in families(5):
        for e in map(frozenset, [(0, 2), (2, 3)]):
            if e not in faces:
                continue
            for r, s, k in [
                ((1, 1), [(2, 1), (1, 2)], (1, 1)),
                ((1, 1), [(2, 1), (1, 2)], (1, 2)),
                ((1, 1), [(2, 2)], (1,)),
                ((1, 1), [(2, 2)], (2,)),
                ((1, 2), [(2, 2), (1, 3)], (1, 1)),
                ((1, 2), [(2, 2)], (1,)),
                ((0, 2), [(1, 2), (0, 3)], (1, 1))]:
                if any(a > b for a, b in zip(shape(e), r)):
                    continue
                v = inspect(faces, e, r, s, k)
                if v:
                    tests += 1
                    strong += v[0]
                    changes += v[1]
                    outside += v[2]
    assert strong and changes and outside
    print('PASS.', tests, 'separated edits with witnesses,', strong,
          'with type-preserving repairs,', changes, 'old promotions,', outside, 'beyond pins.')


if __name__ == '__main__':
    main()
    rectangles()
