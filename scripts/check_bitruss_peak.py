"""Small physical hosts and delayed publication of Bitruss pair summaries.

This is a logical simulation. Snapshot products and replays run eagerly,
but lookups can only see tables whose publication deadline has passed.
"""
from collections import Counter
from itertools import product

from bitruss_stream import Side, Prefix
from check_caps import butterflies, labels


def host(M, diagonal):
    m, n = len(M), len(M[0])
    D = set(range(6*n))
    J = list(range(6*n, 7*n))
    Y = list(range(7*n, 7*n+m))
    C = set(range(7*n+m, 17*n+m))
    rows = [D | set(J[:l]) for l in range(n+1)]
    rows += [D | set(J)]*(2*n) + [D]*(2*n)
    rows += [set(Y)]*(5*n+2 if diagonal else 2*n)
    if diagonal:
        rows += [set(J)]*(3*n)
    for j in range(n):
        rows += [{J[j]} | {Y[i] for i in range(m) if M[i][j]}]*2
    return [D] + [r | C for r in rows], J, Y


def concepts(rows):
    rights = {frozenset().union(*rows)}
    for r in rows:
        rights |= {s & r for s in rights}
    return {(frozenset(i for i, r in enumerate(rows) if s <= r), s) for s in rights}


def cores(rows):
    edges = [{(0, i), (1, j)} for i, r in enumerate(rows) for j in r]
    return labels(set.union(*edges), edges)


def levels(rows):
    # Complement the small explicit peeling oracle with a recomputation by
    # intersections. Each deletion round removes all current minimizers.
    live = [set(r) for r in rows]
    table = {}
    floor = 0
    while any(live):
        raw = {(i, j): 0 for i, r in enumerate(live) for j in r}
        for i, r in enumerate(live):
            for h in range(i):
                common = r & live[h]
                for j in common:
                    raw[i, j] += len(common)-1
                    raw[h, j] += len(common)-1
        floor = max(floor, min(raw.values()))
        for (i, j), v in raw.items():
            if v <= floor:
                table[i, j] = floor
                live[i].remove(j)
    return table


def trial(M, diagonal, tally):
    rows, J, Y = host(M, diagonal)
    n = len(J)
    initial = cores(rows)
    cache = {}

    def state(s):
        if s not in cache:
            graph = [rows[0] | s] + rows[1:]
            if diagonal:
                assert cores(graph) == initial
            lab = levels(graph)
            if n == 1:
                assert lab == labels(lab, butterflies(lab))
            cache[s] = concepts(graph), lab
        return cache[s]

    def check(s, y, births, level):
        old, lab = state(s)
        new, after = state(s | {y})
        assert old <= new and len(new-old) == births
        assert after == {**lab, (0, y): level}
        tally['probes' if y in Y else 'writes', births] += 1

    for bits in product((0, 1), repeat=n):
        s = frozenset()
        for j, y in enumerate(J):
            if bits[j]:
                t = len(s)
                check(s, y, 2+int(diagonal and t > 0),
                      (3*n-j)*(6*n+t) + (3*n*t if diagonal else 0))
                s |= {y}
        for i, y in enumerate(Y):
            h = sum(a*b for a, b in zip(bits, M[i]))
            if h <= 1:
                check(s, y, 2+h, 2*h)
            else:
                # An illegal branch must not be used as the unique-hit proof.
                assert len(concepts([rows[0] | s | {y}] + rows[1:]) - state(s)[0]) > 3
                tally['outside', 0] += 1


def frontier(now, l, q):
    if l >= now:
        return
    if q == 1 or l+2*q <= now:
        yield l, l+q
    else:
        yield from frontier(now, l, q//2)
        yield from frontier(now, l+q//2, q//2)


def delayed(t):
    # Stream in lexicographic order: each cross is complete. Test pair
    # lookup independently of the loss condition, in both orientations.
    length = t*t
    size = 3*t
    edges = list(product(range(size), repeat=2))
    for seq in (edges, [(j, i) for i, j in edges]):
        for base in range(0, len(seq), length):
            prefix = Prefix(size, seq[:base], t)
            side = Side(size, size, seq[:base], t, 2, Counter(), prefix)
            tables = {}
            for now, e in enumerate(seq[base:base+3*length], 1):
                side.record(*e)
                q = 1
                while q <= length and now % q == 0:
                    if base == 0 or now > length or q == length:
                        tables[now-q, now] = side.summarize(now-q, now)
                    q *= 2
                if base and now < 2*length:
                    continue
                parts = list(frontier(now, 0, 4*length))
                assert [i for l, h in parts for i in range(l, h)] == list(range(now))
                assert max(Counter(h-l for l, h in parts).values()) <= 4
                side.stack = [tables[p] for p in parts]
                for i, j in product(range(size), repeat=2):
                    w = set(side.rows[i]) & set(side.rows[j])
                    assert side.lookup(i, j) == (min(3, len(w)), next(iter(w)) if len(w) == 1 else None)


if __name__ == '__main__':
    # The diagonal guard needs 6*n >= 5*n+2. Keep the failed n=1
    # extension as a negative control rather than silently generalizing.
    tiny, _, probe = host([[0]], True)
    assert cores(tiny)[0, 0] == 6
    assert cores([tiny[0] | set(probe)] + tiny[1:])[0, 0] == 7
    tally = Counter()
    for diagonal in (False, True):
        for n in ((2,) if diagonal else (1, 2)):
            for data in product((0, 1), repeat=n*n):
                trial([data[i:i+n] for i in range(0, n*n, n)], diagonal, tally)
        trial([[1, 0, 1], [1, 1, 1], [0, 0, 0], [1, 0, 0]], diagonal, tally)
    for threshold in (1, 2, 4, 8):
        delayed(threshold)
    print('PASS', dict(tally))
