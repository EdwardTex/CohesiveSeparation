"""Recompute labels and closed biclique changes on physical graphs."""
from collections import defaultdict
from itertools import product

from bipartite_gates import ladder, incidence
from check_caps import labels, butterflies
from check_time_events import wiring


def adj(edges):
    left, right = defaultdict(set), defaultdict(set)
    for i, j in edges:
        left[i].add(j)
        right[j].add(i)
    return left, right


def delta(edges, key):
    # Close all intersections on the new neighborhood of the edited row.
    x, y = key
    left, right = adj(edges)
    rights = {frozenset(left[x])}
    for i in right[y]:
        rights |= {v & left[i] for v in rights}
    lost = 0
    for v in rights:
        u = set.intersection(*(right[j] for j in v))
        lost += not any(i not in u and v-{y} <= left[i] for i in left)
        lost += not any(j not in v and u-{x} <= right[j] for j in right)
    return len(rights), lost


def core(edges, a, b):
    L, R = adj(edges)
    bad = [(0, i) for i in L if len(L[i]) < a] + [(1, j) for j in R if len(R[j]) < b]
    while bad:
        side, x = bad.pop()
        src, dst, t = (R, L, a) if side else (L, R, b)
        for y in src.pop(x, ()):
            dst[y].remove(x)
            if len(dst[y]) < t:
                bad.append((1-side, y))
    return set(L), set(R)


def check(host, states, threshold, probe, mode):
    cells, keys, marks, _ = host
    iscore = isinstance(threshold, tuple)
    if iscore:
        a, b = threshold
        expected = 2, 0
    else:
        k = threshold
        expected = {'read': (1, 0), 'lost': (2, 1)}.get(mode, (4 if k == 2 else 2, 0))
    assert len(keys) == len(set(keys))
    live = set(keys)
    inventory = list(butterflies(cells))
    if iscore:
        assert not any(m & live for m in inventory)
        lower = core(cells, a, b-1)
    last = None
    original = None
    for mask, yes in states:
        missing = {e for i, e in enumerate(keys) if not mask >> i & 1}
        H = cells-missing
        for e in live-missing:
            assert delta(H, e) == expected, (mode, threshold, e, delta(H, e))
        if iscore:
            X, Y = core(H, a, b)
            assert (marks[probe] in X) == yes
            now = X | Y
            high_left = core(H, a+1, 2)[0]
            high_right = core(H, 2, b+1)[1]
            assert all(x not in high_left and y not in high_right for x, y in keys)

            low = core(H, a, b-1)
            assert low == lower
            assert all(x in low[0] and y in low[1] for x, y in keys)
            if a == b:
                assert min(labels(set().union(*H), list(map(set, H))).values()) >= a-1
        else:
            now = labels(H, (m for m in inventory if not m & missing))
            assert (now[marks[probe]] >= k) == yes, (k, mode, mask, now[marks[probe]], yes)
            assert min(now.values()) >= k-1
        if not mask:
            original = now
        if mode == 'read' and mask:
            x, y = keys[0]
            capacity = sum(x == i for i, j in cells-{keys[0]}) * sum(y == j for i, j in cells-{keys[0]})
            assert now[x, y] == capacity
            assert any(original[f] < capacity for f in original if x == f[0] or y == f[1]) == any(
                original[f] != now[f] for f in original)
        if last is not None:
            if iscore:
                changed = last != now
            else:
                changed = any(last[e] < k <= now[e] for e in last.keys() & now.keys())
                if mode != 'read' or k == 9:
                    assert changed == any(last[e] != now[e] for e in last.keys() & now.keys())
            assert changed == (not yes if mode in ('lost', 'read') else yes), (threshold, mode, mask, changed, yes)
        if not yes or mode in ('lost', 'read'):
            last = now
    return len(states)


def make(asks, switches, threshold, mode):
    if isinstance(threshold, tuple):
        return incidence(asks, switches, *threshold)
    return ladder(asks, switches, threshold, mode)


def feedback(threshold, mode, bits):
    a, b, c = bits
    yes = (a or b) and c
    if mode in ('read', 'lost'):
        asks = [[] if p else [[]] for p in bits] + [[[0, 1]], [[2], [3]]]
        switches = [4]
        states = [(0, yes), (1, yes)]
    else:
        asks = [[[4]] if p else [[]] for p in bits] + [[[0, 1]], [[2], [3], [5]], [[4]]]
        switches = [5]
        states = [(0, False), (1, yes)]
    return check(make(asks, switches, threshold, mode), states, threshold, 4, mode)


def online(t, n, matrix):
    size, arcs, switches = wiring(n, matrix)
    asks = [[[]] for _ in range(size)]
    for i, (x, y) in enumerate(sorted(arcs)+switches):
        asks[x][0].append(size+i)
        asks.append([[y]])
    toggles = range(len(asks)-len(switches), len(asks))
    states = [(m, bool(m >> (2*n)) and any(m >> i & 1 and m >> (n+j) & 1 for i, j in matrix))
              for m in range(1 << (2*n+1))]
    return check(make(asks, toggles, t, 'online'), states, t, 0, 'online')


if __name__ == '__main__':
    for mode, thresholds in [('feedback', [2, 3, 4, 5, (2, 3), (3, 3), (4, 3), (3, 4)]),
                             ('lost', [2]), ('read', [9, 11, 12])]:
        for t in thresholds:
            cases = [(0, 0, 1), (0, 1, 1)] if t in (11, 12) else product((False, True), repeat=3)
            total = sum(feedback(t, mode, bits) for bits in cases)
            print(mode, t, total, flush=True)
    for t in [2, 3, 4, (2, 3), (3, 3), (3, 4)]:
        total = sum(online(t, 1, m) for m in [set(), {(0, 0)}])
        total += online(t, 2, {(0, 0), (0, 1), (1, 0)})
        print('online', t, total, flush=True)
    print('PASS.')
