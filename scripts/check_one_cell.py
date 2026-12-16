"""Exhaust small inputs on a shared row. Recompute each queried table."""
from itertools import product

from bipartite_gates import Board
from check_bipartite import adj, core
from check_caps import butterflies, labels
from check_causes import dnf
from one_cell import OneCell, affine, sentinel


def rectangle(edges, p, q):
    left, right = adj(edges)
    rows = [s for r in left if len(s := {j for j in left[r] if len(right[j]) >= p}) >= q]

    def extend(rows, start, need, common):
        if need == 0:
            return True
        for i in range(start, len(rows)-need+1):
            meet = rows[i] & common
            if len(meet) >= q and extend(rows, i+1, need-1, meet):
                return True
        return False
    # Anchor on the first row. Ignore rows without even one common column.
    for s in rows:
        candidates = set().union(*(right[c] for c in s))
        candidates = [left[r] & s for r in candidates if len(left[r] & s) >= q]
        if len(candidates) >= p and extend(candidates, 0, p, s):
            return True
    return False


def arrays():
    for a, b, side in product(range(3, 8), range(3, 8), (0, 1)):
        d = Board()
        v, = d.fresh(1)
        affine(d, a, b, v, side, min(a, b)-2)
        assert not any(butterflies(d.cells))
        block = {e for e in d.cells if v not in e}
        rows, cols = adj(block)
        assert all(len(s) == a for s in rows.values())
        assert all(len(s) == b for s in cols.values())


def formulas():
    for clauses in ([[1, -2], [2]], [[-1], [1]], [[1, 2]], [], [[]]):
        d = Board()
        x, u, v = d.fresh(3)
        raw, target = sentinel(d, x, [u, v], 2, clauses)
        assert min(target) >= 4
        for mask in range(4):
            edges = raw | {(x, w) for i, w in enumerate((u, v)) if mask >> i & 1}
            expected = any(not (z & ~mask) and all(
                any(bool(z >> (abs(i)-1) & 1) == (i > 0) for i in c) for c in clauses)
                for z in range(4))
            assert rectangle(edges, *target) == expected


def test(m, relation, expand):
    g = OneCell(m, dnf(m, [1]), dnf(m, [2]), relation=relation)
    assert len(set(g.keys)) == m and len({r for r, _ in g.keys}) == 1
    pad = set()
    if expand:
        # Certify a smaller shift on this instance to keep the full test small.
        pad = g.padding(4)
        top = g.snapshot(-1) | pad
        for a, b in [(2, 5), (5, 2)]:
            assert core(top, a, b) == (set(), set())
        assert not any(butterflies(pad))
    observed = set()
    for mask in range(1 << m):
        raw = g.snapshot(mask)
        graph = raw | pad
        C, T = bool(mask & 1), bool(mask & 2)
        Q = any(all(mask >> i & 1 for i in term) for term in relation)
        observed.add((C, T, Q))
        assert rectangle(graph, *g.target) == Q
        assert (g.core_port in core(g.ring | (raw-g.base), 3, 3)[0]) == C
        if expand:
            now = {(a, b): core(graph, a, b) for a, b in product(range(2, 5), repeat=2)}
            if not mask:
                initial = now
            assert {p for p in now if initial[p] != now[p]} == ({(4, 4)} if C else set())
            assert (g.core_port in now[4, 4][0]) == C
        squares = list(butterflies(graph))
        assert all(s <= raw for s in squares)
        levels = labels(graph, squares)
        if not mask:
            old = levels
        delta = {(v, levels[e]) for e, v in old.items() if levels[e] != v}
        assert delta == ({(1, 2)} if T else set())
        assert levels[g.truss_port] == 1+T
        assert all(levels[e] == g.height for e in raw-g.base)
    print(f'PASS. {1 << m} states with {len(g.base)+len(pad)} initial cells, expanded={expand}.')
    return observed


if __name__ == '__main__':
    arrays()
    formulas()
    test(3, [(0, 2), (1, 2)], False)
    assert len(test(3, [(2,)], False)) == 8
    test(2, [], True)
