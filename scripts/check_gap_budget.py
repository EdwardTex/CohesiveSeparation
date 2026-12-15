"""Finite search for the first viable link with no full-color facet."""
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial

from check_face_branch import subsets
from check_part_gap import test_table
from check_part_link import columns, orientable


def layers(rows, q):
    return [{s for row in rows for s in subsets(row, size)} for size in range(q+1)]


def realizable(faces, colors, e):
    # Every minimal nonface must have size at most e.
    for k in range(e, len(faces)-1):
        for f in faces[k]:
            for v in range(len(colors)):
                if v not in f and f | {v} not in faces[k+1] and all(
                        f-{u} | {v} in faces[k] for u in f):
                    return False
    return True


def port(faces, colors, q, a, h):
    """Return a deficient port and a missing request, or None if not viable."""
    table = test_table(colors, q, a, a+h, faces[a+h])
    live = table({})
    if not live:
        return None
    active = {w for w in faces[a+h] if all(x in live for x in subsets(w, a))}
    ports = {x for w in active for x in subsets(w, a+1)}
    upper = {w for w in faces[a+h+1] if all(x in ports for x in subsets(w, a+1))}
    for x in ports:
        for j in subsets(set(range(q))-{colors[v] for v in x}, h):
            if not any(x <= w and j == {colors[v] for v in w-x} for w in upper):
                return x, j
    raise AssertionError('No deficit. Input should be an optimal short link.')


def search(e, a, h, q, limit, directed=False):
    """Exhaustive up to limit, with colors interchangeable. Returns None at cutoff."""
    assert e >= 2 and a >= 0 and h >= 1 and q >= a+h+1
    assert not directed or e == 2
    end = min(limit, factorial(a+h)*comb(q, a+h))
    for size in range(a+h+1, end+1):
        # Each active vertex belongs to at least h+1 short facets if a>0.
        cols = list(columns(size, 1, h+1 if a else 1))
        for chosen in combinations_with_replacement(cols, q):
            rows = [set() for _ in range(size)]
            colors = []
            for c, blocks in enumerate(chosen):
                for block in blocks:
                    for j in block:
                        rows[j].add(len(colors))
                    colors.append(c)
            if any(len(x) >= q for x in rows):
                continue
            rows = set(map(frozenset, rows))
            if len(rows) != size or any(x < y for x in rows for y in rows):
                continue
            f = layers(rows, q)
            if not f[a+h]:
                continue
            if directed:
                if not orientable(colors, {tuple(sorted(x)) for x in f[2]}, rows):
                    continue
            elif not realizable(f, colors, e):
                continue
            if port(f, colors, q, a, h):
                return size
    return None


def cycle(q):
    """Check every partial assignment, the orientation, and the extra graph facets."""
    colors = [i for i in range(q) for _ in range(2)]
    rows = {frozenset(2*i+(b ^ int(i > k)) for i in range(q) if i != k)
            for b in (0, 1) for k in range(q)}
    f = layers(rows, q)
    assert len(rows) == 2*q and realizable(f, colors, 3)
    assert port(f, colors, q, 1, q-2)
    regular = set()
    for choices in product((None, 0, 1), repeat=q):
        used = [(i, b) for i, b in enumerate(choices) if b is not None]
        x = frozenset(2*i+b for i, b in used)
        if any((i+1 == j and b != c) or (i == 0 and j == q-1 and b == c)
               for (i, b), (j, c) in combinations(used, 2)):
            assert x not in f[len(x)]
            continue
        regular.add(x)
        # Orient a surviving pair forward iff the two bits agree.
        transitive = not any(b == d != c for (_, b), (_, c), (_, d) in combinations(used, 3))
        assert transitive == (x in f[len(x)])
    maximal = {x for x in regular if not any(x | {v} in regular
               for v in range(2*q) if v not in x)}
    assert (maximal == rows) == (q <= 5)
    return len(maximal)


def main():
    assert search(2, 0, 2, 3, 3) == 3
    assert search(2, 1, 1, 3, 6) == 6
    assert search(2, 1, 1, 3, 3, directed=True) == 3
    assert search(3, 1, 1, 3, 3) == 3
    assert search(4, 1, 2, 4, 4) == 4
    assert search(4, 2, 1, 4, 4) == 4
    for q in range(3, 10):
        b = cycle(q)
        if q >= 6:
            assert b > 2*q
        print(f'q={q}: {b} graph facets in the cycle construction, {2*q} after orientation')
    print('PASS. Six finite optima, plus cycle constructions on 3..9 colors.')


if __name__ == '__main__':
    import sys
    if len(sys.argv) == 1:
        main()
    else:
        mode = sys.argv[1] == '--directed'
        print(search(*map(int, sys.argv[2 if mode else 1:]), directed=mode))
