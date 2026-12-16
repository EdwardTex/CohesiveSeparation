"""Check cycle/flow role projections against a direct directed truss computation."""
from itertools import count, product
from check_clones import directed


def base(high, low, enabled):
    """An AND gate with two inputs, feedback and a distinguished relay z."""
    ids = count()
    side, links = {}, {}

    def node(s):
        v = next(ids)
        side[v] = s
        return v

    def link(v, w, red):
        assert side[v] != side[w]
        key = (v, w) if not side[v] else (w, v)
        assert key not in links
        links[key] = int(not red)

    def fill(v, red, blue):
        if not red and not blue:
            return
        n = high + low
        pools = [[node(s) for _ in range(n)] for s in (0, 1)]
        for i, j in product(range(n), repeat=2):
            link(pools[0][i], pools[1][j], (i-j) % n < high)
        for j, w in enumerate(pools[1-side[v]][:red+blue]):
            link(v, w, j < red)

    root, out, first, second = [node(0) for _ in range(4)]
    z = None
    for v, inputs, required in [(root, [out], 1), (out, [first, second], 2),
                                (first, [root], 1), (second, [root] if enabled else [], 1)]:
        fill(v, high-required, low)
        for u in inputs:
            w = node(1)
            if v == root:
                z = w
            link(v, w, True)
            link(u, w, False)
            fill(w, high, low-1)
    return side, links, z, (root, out, first, second)


def build(side, links, high, red_cycle):
    ids = count(len(side))
    apex = [next(ids) for _ in range(high)]
    spokes = {(a, v): ((a, v) if not side[v] else (v, a)) for a in apex for v in side}
    main = {}
    guard = set()
    m = (high+1)//2

    def protect(u, v):
        parts = [[next(ids) for _ in range(m)] for _ in range(7)]
        parts[0][0], parts[1][0] = u, v
        for i in range(7):
            for j in (1, 2, 4):
                guard.update(product(parts[i], parts[(i+j) % 7]))

    for (u, v), color in links.items():
        cycle = (color == 0) == red_cycle
        a, b = (u, v) if cycle else (v, u)
        main[u, v] = (a, b)
        for _ in range(high):
            z = next(ids)
            if cycle:
                protect(a, z)
                protect(z, b)
            else:
                protect(b, z)
                protect(z, a)
    return apex, spokes, main, guard, m


def predicted(side, links, z, gates, high, low, a, b, active, enabled):
    # Direct formulas for each possible neighbourhood, no core decompositions.
    if a > high or b > low:
        return set()
    if a < high:
        return set(side) if active else set(side)-{z}
    literal = {gates[3]} if not enabled else set()
    if b < low:
        return set(side)-literal-(set() if active else {z, gates[0]})
    if active and enabled:
        return set(side)
    return set(side)-set(gates)-{v for (u, v) in links if u in gates and links[u, v] == 0
                                 and any((w, v) in links and links[w, v] == 1 for w in gates)}


def check(high, low, enabled, red_cycle):
    side, links, z, gates = base(high, low, enabled)
    apex, spokes, main, guard, m = build(side, links, high, red_cycle)
    full = set(main.values()) | set(spokes.values()) | guard
    assert len(full) == len(set(map(frozenset, full)))
    edit = spokes[apex[0], z]
    tested = 0
    for opened in (False, True):
        graph = full if opened else full-{edit}
        for a, b in product(range(high+2), repeat=2):
            c, f = (a, b) if red_cycle else (b, a)
            expected = guard.copy() if c <= 2*m and f <= 3*m else set()
            if max(a, b) <= high:
                sets = []
                for x in apex:
                    available = opened or (x != apex[0] and max(a, b) < high)
                    current = predicted(side, links, z, gates, high, low, a, b, available, enabled)
                    sets.append(current)
                    expected.update(spokes[x, v] for v in current)
                for e, color in links.items():
                    if sum(set(e) <= live for live in sets) >= (a, b)[color]:
                        expected.add(main[e])
            actual = directed(graph, c, f)
            assert expected == actual, (high, low, enabled, red_cycle, opened, a, b,
                                        list(expected-actual)[:5], list(actual-expected)[:5])
            tested += 1
    return tested


def matrix_cell(high, red_cycle):
    """Twin groups in an actual cell, including arms installed before activation."""
    low = high-1
    ids = count()
    left, right = [[next(ids) for _ in range(high)] for _ in range(2)]
    point = [next(ids)]
    extra = [[next(ids)] for _ in range(high-1)]
    blocks = [(left, right)]
    for tip in extra+[point]:
        blocks.extend([(right, tip), (tip, left) if red_cycle else (left, tip)])
    guard, skeleton = set(), set()
    for a, b in blocks:
        skeleton.update(product(a, b))
        for _ in range(low):
            w = [next(ids)]
            # The arm role is opposite that of the main triangle.
            for first, second in ([(a, w), (w, b)] if red_cycle else [(b, w), (w, a)]):
                parts = [first[:], second[:]] + [[] for _ in range(5)]
                for part in parts:
                    part.extend(next(ids) for _ in range(high-len(part)))
                for i in range(7):
                    for step in (1, 2, 4):
                        guard.update(product(parts[i], parts[(i+step) % 7]))
    assert not skeleton & guard
    assert len(skeleton | guard) == len(set(map(frozenset, skeleton | guard)))
    for u, v in product((0, 1), repeat=2):
        dead = set()
        if not u:
            dead.add(left[0])
        if not v:
            dead.add(right[0])
        core = {e for e in skeleton if point[0] not in e or not dead.intersection(e)}
        graph = guard | core
        for group in (left, right):
            if group[0] not in dead:
                stars = {(frozenset(y for x, y in graph if x == a),
                          frozenset(x for x, y in graph if y == a)) for a in group}
                assert len(stars) == 1
        for i, j in [(high, low), (high-1, low), (high+1, 0), (0, low+1)]:
            c, f = (i, j) if red_cycle else (j, i)
            projected = core if i <= high-bool(dead) and j <= low else set()
            assert directed(graph, c, f) == guard | projected



if __name__ == '__main__':
    print('PASS.', sum(check(h, l, truth, direction) for h, l in [(2, 1), (2, 2), (3, 2)]
                       for truth, direction in product((False, True), repeat=2)),
          'cycle / flow snapshots with both axes and role reversal')
    for k, red in product((2, 3), (False, True)):
        matrix_cell(k, red)
    print('PASS. 64 grouped online cell profiles')
