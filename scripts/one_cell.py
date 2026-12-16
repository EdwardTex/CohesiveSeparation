"""Share one optional cell per bit among Bi-Core, Bitruss and Biclique.

The raw network and the high-degree attachments are separate so that large
instances can use the projection proof without materializing every block.
"""
from collections import defaultdict
from itertools import combinations, count, product
from math import comb, isqrt

from bipartite_gates import Board, ladder
from causes import choices, cone_input


def sentinel(board, x, y, n, clauses):
    """One mandatory row tests every input. Return cells and both quotas."""
    assert n >= len(y)
    if any(not c for c in clauses):
        n += 1
        clauses = [[n], [-n]]
    groups = choices(n, clauses, max(0, 3-n-len(clauses))) + [[0]]
    vertices = [(i, j) for i, part in enumerate(groups) for j in range(len(part))]
    center = vertices[-1]
    rows = dict(zip(vertices, board.fresh(len(vertices))))
    # Three isolated vertices in the source raise the left target to at least four.
    spare = board.fresh(3)
    cells = set()
    for a, b in combinations(vertices, 2):
        u, v = groups[a[0]][a[1]], groups[b[0]][b[1]]
        if a[0] == b[0] or (u and u == -v):
            continue
        controlled = b == center and a[0] < len(y) and a[1] == 0
        if controlled:
            col = y[a[0]]
        else:
            col, = board.fresh(1)
            cells.add((x, col))
        cells.update((r, col) for vtx, r in rows.items() if vtx != a and vtx != b)
        cells.update((r, col) for r in spare)
    k = len(groups)
    return cells, (len(rows)+len(spare)-k+1, comb(k, 2))


def pairs(board, x, y, relation):
    """A singleton or pair of enabled inputs completes a 4 by 4 rectangle."""
    cells = set()
    for term in relation:
        assert 1 <= len(term) <= 2 and tuple(sorted(set(term))) == tuple(term)
        assert 0 <= term[0] and term[-1] < len(y)
        rows, cols = board.fresh(3), board.fresh(4-len(term))
        cells.update(product(rows, [y[i] for i in term]+cols))
        cells.update(product([x], cols))
    return cells, (4, 4)


def modulus(k):
    p = k
    while any(p % i == 0 for i in range(2, isqrt(p)+1)):
        p += 1
    return p


def affine(board, a, b, owner, shore, attach=0):
    """Row degree a, column degree b. Identify one point if attach=0.
    Otherwise connect owner to entries of one parallel class."""
    p = modulus(max(a, b))
    rows, cols = board.fresh(p*b), board.fresh(p*a)
    if attach:
        opposite = (cols, rows)[shore]
        assert attach <= p
        for w in opposite[:attach]:
            board.cells.add((w, owner) if shore else (owner, w))
    else:
        (rows, cols)[shore][0] = owner
    for i, u, j in product(range(b), range(p), range(a)):
        board.cells.add((rows[i*p+u], cols[j*p+(i*j+u) % p]))


def feedback(asks):
    return [gate+[[0]] for gate in asks]


def support_bound(cells):
    rows, cols = defaultdict(set), defaultdict(set)
    for u, v in cells:
        rows[u].add(v)
        cols[v].add(u)
    return max((sum(len(rows[u] & rows[w])-1 for w in cols[v] if w != u)
                for u, v in cells), default=0)


class OneCell:
    def __init__(self, m, c, t, *, formula=None, relation=None):
        assert (formula is None) != (relation is None)
        board = Board()
        x, = board.fresh(1)
        y = board.fresh(m)
        self.keys = list(product([x], y))
        slots = range(1, m+1)
        cells, cols, q = cone_input(feedback(c), slots)
        loc = {-1: x, **dict(zip(cols, y))}
        for j in sorted(set().union(*cells)-loc.keys()):
            loc[j], = board.fresh(1)
        self.ring = {(loc[u], loc[v]) for u, v in cells}
        self.core_port = loc[q]
        board.cells.update(self.ring)

        def contact(net, k):
            a, b = net.fresh(2)
            net.cells.add((a, b))
            return (a, b), (a, b)

        grid, ports, marks, _ = ladder(feedback(t), slots, 2, make_switch=contact)
        names = sorted(set().union(*grid))
        cod = dict(zip(names, board.fresh(len(names))))
        self.truss_port = tuple(cod[u] for u in marks[0])
        board.cells.update((cod[u], cod[v]) for u, v in grid)
        for (a, b), v in zip(ports, y):
            board.solid((x, cod[b]), 2)
            board.solid((cod[a], v), 2)

        if formula is not None:
            raw, self.target = sentinel(board, x, y, *formula)
        else:
            raw, self.target = pairs(board, x, y, relation)
        self.selector = raw
        full = raw | set(self.keys)
        self.height = h = max(2, support_bound(full))
        for e in sorted(raw):
            board.solid(e, h)
        for e in self.keys:
            board.extra(e, h, h)
        assert not set(self.keys) & board.cells
        self.base = board.cells
        self.k = 1+max(3, max(degrees(self.base | set(self.keys)).values()))

    def snapshot(self, mask):
        return self.base | {e for i, e in enumerate(self.keys) if mask >> i & 1}

    def padding(self, k=None):
        """Generate all degree blocks. A custom k requires separate verification."""
        k = self.k if k is None else k
        assert k >= 4
        pad = Board()
        pad.ids = count(1+max(degrees(self.base | set(self.keys))))
        for shore in (0, 1):
            for u in sorted({e[shore] for e in self.ring}):
                affine(pad, k, k, u, shore, k-3)
            for u in sorted({e[shore] for e in self.keys}):
                affine(pad, k-1, k, u, shore)
                affine(pad, k, k-1, u, shore)
        return pad.cells


def degrees(cells):
    result = {}
    for e in cells:
        for v in e:
            result[v] = result.get(v, 0)+1
    return result
