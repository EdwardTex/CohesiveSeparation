"""Finite schedules for the alternating game. No graph or PH oracle is used."""
from functools import cache
from itertools import combinations, product


def words(n):
    return product(range(2), repeat=n)


def table(r, width):
    # A slot contains one physical test for each permitted (choice, flag).
    n = r*width
    slots = [('prefix', i) for i in range(6)]
    slots += [('play', i) for i in range(n)]
    slots += [('code', i) for i in range(2+2*n)]
    flags = {}
    queries = []
    for kind, i in slots:
        if kind == 'play' and i >= width:
            flags[kind, i] = i-width
        if kind == 'code' and r > 1:
            flags[kind, i] = n-2*width
        for b, p in product(range(1+(kind == 'play')), range(1+((kind, i) in flags))):
            queries.append((kind, i, b, p))

    def build(y, x=None, tag=0, flip=None):
        code = (1, 1)+x+y if x is not None else (0, 0)+(0,)*n+y[:n-width]+(0,)*width
        out = []
        for kind, i, b, p in queries:
            if kind == 'prefix':
                v = i < 3
            elif kind == 'code':
                v = code[i]
            else:
                v = y[i] if i < n-width else 0
                if tag and x[i] != b:
                    v ^= 1
            active = (kind, i) not in flags or p == y[flags[kind, i]]
            out.append(int(v) ^ int(flip == (kind, i) and active))
        return tuple(out)

    rows = []
    for u in words(n-width):
        y = u+(0,)*width
        rows.append((build(y), True))
        for s in slots:
            rows.append((build(y, flip=s), False))
    for x, y in product(words(n), repeat=2):
        rows.extend([(build(y, x), True), (build(y, x, 1), (x, y))])
    return slots, queries, rows


def mask(row):
    return sum(b << i for i, b in enumerate(row))


def singles(x):
    while x:
        yield x & -x
        x &= x-1


@cache
def minimal(edges):
    chosen = []
    for e in sorted(edges, key=int.bit_count):
        if not any(e & f == f for f in chosen):
            chosen.append(e)
    return tuple(chosen)


def disjoint(edges):
    seen = count = 0
    for e in edges:
        if not e & seen:
            seen |= e
            count += 1
    return count


@cache
def hit(edges, k):
    if not edges:
        return True
    if disjoint(edges) > k:
        return False
    return any(hit(tuple(e for e in edges if not e & t), k-1)
               for t in singles(edges[0]))


def conflicts(rows):
    return minimal(frozenset(x ^ y for x, u in rows for y, v in rows if u and not v))


def solve(rows, budget, r):
    # Independent exhaustive minimax. A packing of disjoint differences
    # against one fixed row lower bounds its remaining path length.
    differences = [minimal(frozenset(x ^ y for y, v in rows if u != v))
                   for x, u in rows]
    if r == 1:
        return hit(conflicts(rows), budget)
    assert r == 2
    tests = list(singles((1 << max(x.bit_length() for x, _ in rows))-1))

    def first(start, chosen, left):
        if any(disjoint(e for e in es if not e & chosen) > left for es in differences):
            return False
        groups = {}
        for x, v in rows:
            groups.setdefault(x & chosen, []).append((x, v))
        if all(hit(conflicts(g), left) for g in groups.values()):
            return True
        return left > 0 and any(first(i+1, chosen | tests[i], left-1)
                                for i in range(start, len(tests)))
    return first(0, 0, budget)


def win(r, good, x=(), y=()):
    if len(x) == r:
        return good(x, y)
    return any(all(win(r, good, x+(b,), y+(p,)) for p in (0, 1)) for b in (0, 1))


def decision():
    for r in (1, 2):
        slots, queries, rows = table(r, 1)
        n = 1 << (2*r)
        # All one-round games. At two rounds include delayed information,
        # universally winning choices, and both sparse and dense tables.
        games = list(range(1 << n)) if r == 1 else [
            sum(1 << mask(x+y) for x, y in product(words(r), repeat=2)
                if (x[i] == y[j])) for i, j in product(range(2), repeat=2)]
        if r == 2:
            games += [0, 65535, 0xeeee, 0xeeee ^ 0x0880, 0xffef, 0xfeee, 0xacff, 0x3333]
        for f in games:
            def good(x, y):
                return bool(f >> mask(x+y) & 1)
            real = [(mask(row), v if isinstance(v, bool) else good(*v)) for row, v in rows]
            assert solve(real, len(slots), r) == win(r, good), (r, f)
        print('Minimax:', r, 'rounds,', len(queries), 'queries,', len(games), 'games')


def schedules(r, width):
    slots, queries, rows = table(r, width)
    # Enumerate every causal policy on the width-one examples.
    size = sum(1 << (t*width) for t in range(r))*width
    policies = words(size) if width == 1 else [(0,)*size, (1,)*size]
    for policy in policies:
        def block(y):
            p = width*sum(1 << (t*width) for t in range(len(y)//width))
            start = p+width*mask(y)
            return policy[start:start+width]

        required = set()
        groups = {}
        for row, pay in rows:
            hist, seen = (), []
            if isinstance(pay, tuple):
                x, y = pay
                if all(block(y[:t*width]) == x[t*width:(t+1)*width] for t in range(r)):
                    required.add(pay)
            for t in range(r):
                choice = block(hist)
                stage = []
                for j, (kind, i, b, p) in enumerate(queries):
                    if kind == 'prefix':
                        ask = t == 0
                    elif kind == 'play':
                        ask = i//width == t and b == choice[i % width] and (
                            not t or hist[i-width] == p)
                    else:
                        ask = t == r-1 and (not t or hist[-width] == p)
                    if ask:
                        seen.append(row[j])
                        if kind == 'play':
                            stage.append(row[j])
                hist += tuple(stage)
            assert len(seen) == len(slots)
            groups.setdefault(tuple(seen), set()).add(pay)
        actual = set()
        for g in groups.values():
            if len(g) > 1:
                assert True in g and False not in g and len(g) == 2
                actual |= g-{True}
        assert actual == required
    print('Policies checked:', r, 'rounds, width', width)


def rails():
    # Test the actual monotone extension on an exhaustive small truth table.
    slots, _, rows = table(1, 1)
    n = (len(rows)-1).bit_length()
    w = len(rows[0][0])
    for i, (row, v) in enumerate(rows):
        assert 2 <= sum(row[:6]) <= 4
        if v is not False:
            assert row[0]
    for u in range(1 << (2*n)):
        rails = [(u >> (2*j)) & 3 for j in range(n)]
        c, f = 3 in rails, 0 not in rails
        val = [(a+(0,), p is True) for x in range(1 << n)
               if all(t & (1 << (x >> j & 1)) for j, t in enumerate(rails))
               for a, p in [rows[x % len(rows)]]]
        for b in (0, 1):
            p = any(label for _, label in val)
            neg = any(not label for _, label in val)
            out = tuple(int((i != w or b) and (
                (i == 0 and b) or c or (f and ((neg and a) or (b and ((p and a) or neg))))))
                for i in range(w+1) for a in [any(row[i] for row, _ in val)])
            if c:
                assert out == (1,)*w+(b,)
            elif not f:
                assert out == (b,)+(0,)*w
            elif p == b:
                assert out == val[0][0]
            else:
                assert out == (b,)*(w+1)


if __name__ == '__main__':
    from check_probe_cover import physical_alarm
    for dependent in (False, True):
        physical_alarm(hide_last=True, dependent=dependent)
    decision()
    for r, width in [(1, 1), (2, 1), (3, 1), (2, 2)]:
        schedules(r, width)
    rails()
    print('PASS. Hidden edge, slot queries, delayed disclosure and marker extension.')
