"""Recompute the complete image of old-vertex change observations."""
from itertools import combinations, count, product
from functools import cache
from check_trace_budget import peel
from trace_budget import regular


def subsets(s):
    x = s
    while True:
        yield x
        if not x:
            break
        x = (x-1) & s


def levels(vertices, records):
    # All levels, including old vertices of degree zero.
    k, live, out = 1, set(vertices), []
    while live:
        live = peel(live, (e for e in records if e <= live), {v: k for v in live})
        if live:
            out.append(sum(1 << x for x in live))
        k += 1
    return tuple(out)


def delta(x, y):
    return sum(1 << i for i in range(max(len(x), len(y))) if
               i >= min(len(x), len(y)) or x[i] != y[i])


def check(n, edges):
    vertices = range(n)
    all_edges = (1 << len(edges))-1

    @cache
    def cores(m):
        return levels(vertices, [e for j, e in enumerate(edges) if m >> j & 1])

    def colors(m):
        return [sum(all(v >> x & 1 for x in e) for v in cores(m)) for e in edges]

    cases = 0
    for upper in range(all_edges+1):
        hi = cores(upper)
        for base in subsets(upper):
            lo = cores(base)
            enabled = upper ^ base
            possible = delta(lo, hi)
            # Coordinates are encoded from 0 for level 1.
            for down in [False, True]:
                start = upper if down else base
                observed = {delta(cores(start), cores(base | m)) for m in subsets(enabled)}
                c = colors(start)
                required = {}
                for i in range(len(hi)):
                    if not possible >> i & 1:
                        continue
                    # Find every missing lower (upper in deletion mode)
                    # cut by actually testing the corresponding subhost.
                    req = 0
                    for a in (range(i+1, len(hi)) if down else range(i)):
                        kept = sum(1 << j for j, x in enumerate(c) if x >= a+1)
                        ans = delta(cores(start), cores(base | (enabled & kept)))
                        if not ans >> i & 1:
                            req |= 1 << a
                    required[i] = req | 1 << i
                    block = required[i]
                    assert block.bit_count() == block.bit_length()-(block & -block).bit_length()+1
                for a, b in combinations(required.values(), 2):
                    assert not a & b or a & b in (a, b)
                predicted = {m for m in subsets(possible) if all(
                    not (m >> i & 1) or m & need == need for i, need in required.items())}
                assert predicted == observed, (edges, base, upper, down, predicted, observed)
                cases += 1
    print(n, 'vertices,', len(edges), 'possible records,', cases, 'host/direction pairs')
    return cases


def families(n):
    for start in product(*(range(k+1) for k in range(n))):
        if all(start[i] >= start[j] for j in range(n) for i in range(start[j], j)):
            yield start


def realize(start, r, down):
    n, ids = len(start), count()
    fixed, choices, hubs = set(), [], []
    K = n+2
    # A single group for each principal ideal, counting its optional records.
    for j, a in enumerate(start):
        x = next(ids)
        hubs.append(x)
        c = n-j-1 if down else a

        def pin():
            return frozenset([x, *(next(ids) for _ in range(r-1))])
        fixed.update(pin() for _ in range(c))
        choices.append([pin() for _ in range(j-a+1)])
    for v in sorted(set().union(*fixed, *sum(choices, []))-set(hubs)):
        fixed.update(regular(ids, r, K, v))
    V = set(hubs).union(*fixed)
    start_graph = fixed | set(sum(choices, [])) if down else fixed
    start_core = levels(V, start_graph)
    for j, a in enumerate(start):
        H = start_graph ^ set(choices[j])
        lo, hi = (n-j, n-a) if down else (a+1, j+1)
        assert delta(start_core, levels(V, H)) == (1 << hi)-(1 << (lo-1))


def slices():
    total = 0
    for start in families(4):
        words = [m for m in range(16) if all(not m >> j & 1 or all(
            m >> i & 1 for i in range(a, j)) for j, a in enumerate(start))]
        for pattern in product((0, 1, None), repeat=4):
            live = [m for m in words if all(x is None or m >> i & 1 == x
                                            for i, x in enumerate(pattern))]
            # Arbitrary labels are allowed. For very large slices use
            # representative labelings, not a monotonicity assumption.
            patterns = range(1 << len(live)) if len(live) <= 9 else range(0, 65536, 127)
            for code in patterns:
                d = {x ^ y for i, x in enumerate(live) for j, y in enumerate(live)
                     if code >> i & 1 and not code >> j & 1}
                forced = sum(x for x in d if x.bit_count() == 1)
                assert all(x & forced for x in d)
                total += 1
    print(total, 'partial transcripts and labelings')


def mixed():
    path = {frozenset(e) for e in [(0, 1), (1, 2)]}
    delete, insert = frozenset([0, 1]), frozenset([0, 2])
    def read(g):
        return delta(levels(range(3), path), levels(range(3), g))
    assert [read(path ^ edits) for edits in (set(), {delete}, {insert}, {delete, insert})] == [0, 1, 2, 0]


if __name__ == '__main__':
    mixed()
    check(4, list(map(frozenset, combinations(range(4), 2))))
    check(5, list(map(frozenset, combinations(range(5), 3))))
    check(4, [frozenset(e) for k in (2, 3) for e in combinations(range(4), k)])
    for r, down, forest in product((2, 3), (False, True), families(3)):
        realize(forest, r, down)
    slices()
    print('PASS. Both directions, interval ideals, star realizations and forced probes.')
