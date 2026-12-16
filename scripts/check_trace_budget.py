"""Independent incidence peeling for rank, shared root and input cost."""
from collections import Counter, defaultdict
from itertools import combinations, count, product

from check_caps import labels
from check_causes import dnf
from check_uniform import simplices
from trace_budget import FixedTarget, RankHost, facets, regular, tests


def peel(objects, motifs, need):
    live = set(objects)
    by = defaultdict(list)
    for f in motifs:
        for x in f:
            by[x].append(f)
    deg = {x: len(by[x]) for x in live}
    bad = [x for x in live if deg[x] < need[x]]
    while bad:
        x = bad.pop()
        if x not in live:
            continue
        live.remove(x)
        for f in by[x]:
            if f-{x} <= live:
                for v in f-{x}:
                    deg[v] -= 1
                    if deg[v] < need[v]:
                        bad.append(v)
    return live


def clique(inventory, H, r, k):
    # Generate the entire next rank from its complete lower shadows.
    layer = {frozenset().union(*f) for f in inventory if f <= H}
    for n in range(r+1, k):
        groups = defaultdict(list)
        for e in layer:
            key = tuple(sorted(e))
            groups[key[:-1]].append(key[-1])
        nxt = set()
        for start, last in groups.items():
            for x, y in combinations(last, 2):
                u = frozenset((*start, x, y))
                if all(u-{z} in layer for z in start):
                    nxt.add(u)
        layer = nxt
        if not layer:
            return False
    return bool(layer)


def test(r, s, m, c, t, clauses, expanded=False, patterns=None, fixed=None):
    if fixed is None:
        g = RankHost(r, s, m, dnf(m, c), dnf(m, t), m, clauses, patterns=patterns)
    else:
        assert s == r-1
        g = FixedTarget(r, m, dnf(m, c), dnf(m, t), *fixed)
    assert sum(map(len, g.bundles)) == 2*m-g.q
    if patterns is None:
        assert g.q == min(m, (r-s).bit_length())
    # Remove the degree offsets, leaving exactly the local quotas.
    allowed = set(g.need) | g.permanent
    need = {**g.need, **{v: 0 for v in g.permanent}}
    full = g.snapshot(-1)
    net = {e for e in full if e <= allowed}
    assert net == g.wires | set(g.extra) | facets(g.center, r)
    initial_degree = Counter(u for f in net-set().union(*g.bundles) for u in f)
    assert all(initial_degree[w] >= b-1 for w, b in need.items())
    inventory = list(simplices(full))
    assert not any(f & (g.wires | set(g.extra)) for f in inventory)
    by = Counter(e for f in inventory for e in f)
    for line in g.path:
        assert all(by[e] == 3 for e in line[1:])
    if expanded:
        extra = g.expand_simplex(3)
        print('Expanded support padding', len(extra), flush=True)
    for mask in range(1 << m):
        C, T = [any(x & mask == x for x in terms) for terms in (c, t)]
        Q = any(not a & ~mask and all(
            any(bool(a >> (abs(v)-1) & 1) == (v > 0) for v in clause)
            for clause in clauses) for a in range(1 << m))
        if fixed is not None:
            Q = any(all(mask >> i & 1 for i in z) for z in g.relation)
        H = g.snapshot(mask)
        live = peel(allowed, H & net, need)
        active = peel(H, (f for f in inventory if f <= H),
                      {e: 3 if e in g.logical else 0 for e in H})
        if not mask:
            L0, A0 = live, active & g.logical
        assert (live != L0) == (g.core_probe in live) == C
        assert (active & g.logical != A0) == (g.truss_probe in active) == T
        assert clique(inventory, H, r, g.target) == Q
        if expanded:
            table = labels(H | extra, simplices(H | extra))
            assert all(table[e] == 2+(e in active) for e in g.logical)
            assert all(table[e] == 3 for e in g.solid | (set(g.keys) & H))
            if not mask:
                initial = table
            assert {(d, table[e]) for e, d in initial.items() if d != table[e]} == (
                {(2, 3)} if T else set())
    print('PASS. Rank', r, 'root', s, 'shared', g.q, 'states', 2**m,
          'all-on raw records', len(full), flush=True)


def contexts(k):
    m = (2*k+2)**3
    blocks = list(tests(m, k))

    def yes(on):
        for block, flag, words in blocks:
            outside = on-block
            if flag <= on and len(outside) >= 2:
                return True
            if any(words[i] <= on for i in outside):
                return True
        return False

    examples = [list(range(k)), list(range(m-k, m)),
                [min(b) for b, _, _ in blocks[:k]]]
    for group in examples:
        U = set(group)
        _, flag, words = next(entry for entry in blocks if U.isdisjoint(entry[0]))
        for i in group:
            assert yes({i} | words[i])
            assert all(not yes((words[i] | {i})-{x}) for x in words[i] | {i})
            for j in U-{i}:
                assert yes({i, j} | flag)
                assert not yes(words[i] | {j} | flag)
        for mask in range(1, 1 << k):
            J = {v for i, v in enumerate(group) if mask >> i & 1}
            assert not yes((U-J).union(*(words[i] for i in J)))



def main():
    for r, b in product(range(3, 7), range(2, 8)):
        block = set(regular(count(1), r, b, 0))
        assert len(block) == b*b and set(Counter(x for f in block for x in f).values()) == {b}
        assert not list(simplices(block))
    for k in range(2, 7):
        contexts(k)
    print('PASS. Regular blocks and quadratic test codes.', flush=True)
    test(4, 0, 3, [3, 4], [5, 2], [[2, -3], [1]], patterns=[1, 1, 2, 2, 3, 3])
    for r, s in [(3, 0), (3, 1), (3, 2), (4, 0), (4, 1), (4, 3), (5, 1)]:
        test(r, s, 3, [1], [2], [[3]])
    test(4, 0, 4, [3, 5, 10], [6, 9], [[2, 3], [-3, 4]])
    test(3, 1, 1, [1], [1], [[1]], True)
    test(3, 2, 3, [1], [2], [], fixed=(1, [(0, 1), (0, 2)]))
    test(4, 3, 3, [3, 4], [6], [], fixed=(0, [(0,), (2,)]))
    test(3, 2, 2, [1, 2], [], [], fixed=(0, []))


if __name__ == '__main__':
    main()
