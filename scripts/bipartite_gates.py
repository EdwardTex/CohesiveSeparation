"""Physical bipartite graphs. Each pair is ordered (row, column)."""
from itertools import count, product


class Board:
    def __init__(self):
        self.ids = count()
        self.cells = set()

    def fresh(self, n):
        return [next(self.ids) for _ in range(n)]

    def block(self, rows, cols):
        self.cells.update(product(rows, cols))

    def solid(self, e, k):
        self.block([e[0], *self.fresh(1)], [e[1], *self.fresh(k)])

    def extra(self, e, t, k):
        # Each square contributes once. Its three other cells are permanent.
        for _ in range(t):
            a, b = self.fresh(2)
            for f in [(e[0], b), (a, e[1]), (a, b)]:
                self.solid(f, k)

    def switch(self, k):
        # The gate supplies one butterfly on the returned port.
        x, y, z = self.fresh(3)
        A = self.fresh(2)
        B = self.fresh(max(2, k-1))
        self.block([x, z], B)
        self.block(A, [y])
        if k == 2:
            w, = self.fresh(1)
            self.block(A, [w])
            for a, b in zip(A, B):
                self.cells.add((a, b))
                self.extra((a, b), 1, k)
                self.extra((a, w), 1, k)
            self.extra((z, B[1]), 1, k)
            port = (z, B[0])
        else:
            W = self.fresh(k-2)
            self.block(A, W)
            self.block(A, [B[0]])
            self.block([A[0]], B)
            port = (A[1], W[0])
            for f in product(A, W):
                if f != port:
                    self.extra(f, 1, k)
            if k == 3:
                for b in B:
                    self.extra((z, b), 1, k)
        self.cells.add((x, y))
        return (x, y), port

    def read(self, k):
        # One birth. Its old support test reads the complement of the gate.
        assert k == 9 or k >= 11
        a = (k+2)//3
        t = (k-1)//2
        assert t >= a+1
        A = self.fresh(a)
        B = self.fresh(3)
        x, y, z = self.fresh(3)
        self.block([x], B)
        self.block(A, [y, *B, *self.fresh(k)])
        for f in product(self.fresh(t-a), B):
            self.solid(f, k)
        for i, j in [(1, 2)]*2 + [(0, 2)]*(k-2*t-1):
            u, = self.fresh(1)
            self.solid((u, B[i]), k)
            self.solid((u, B[j]), k)
        self.solid((z, B[1]), k)
        port = (z, B[0])
        self.cells.add(port)
        self.extra(port, k-t-2, k)
        self.cells.add((x, y))
        return (x, y), port

    def lost(self):
        # One loss. The pivot row also lies in the output gate.
        x, y, c, w = self.fresh(4)
        self.block(self.fresh(2), [y, c, w])
        self.cells.update([(x, y), (x, c)])
        self.extra((x, c), 1, 2)
        return (x, y), (x, c)


def ladder(asks, switches, k, mode='feedback', *, make_switch=None):
    board = Board()
    ports = [[] for _ in asks]
    keys = []
    special = set()
    for i in switches:
        if make_switch is not None:
            e, contact = make_switch(board, k)
        elif mode == 'read':
            e, contact = board.read(k)
        elif mode == 'lost':
            assert k == 2
            e, contact = board.lost()
        else:
            e, contact = board.switch(k)
        keys.append(e)
        ports[i].append(contact)
        special.add(contact)
    for i, clauses in enumerate(asks):
        for options in clauses:
            f = tuple(board.fresh(2))
            ports[i].append(f)
            for j in options:
                ports[j].extend([f, f])
    fixed, logical, marks = set(), set(), []
    for row in ports:
        length = 6*len(row)+6
        left, right = board.fresh(length), board.fresh(length)
        for i, (a, b) in enumerate(row):
            left[6*i], right[6*i+1] = a, b
        marks.append((left[0], right[0]))
        for i in range(length):
            logical.add((left[i], right[i]))
            fixed.add((left[i], right[i-1]))
            e = (left[i-1], right[i])
            if e not in special:
                (logical if e in row else fixed).add(e)
    assert not (fixed & logical or logical & special or fixed & special)
    board.cells.update(logical)
    for f in sorted(logical):
        board.extra(f, k-2, k)
    for f in sorted(fixed):
        board.solid(f, k)
    return board.cells, keys, marks, logical


def incidence(asks, switches, a, b):
    """Return the standard network without externally controlled rows."""
    return contact_network(asks, switches, a, b, ())[:4]


def contact_network(asks, switches, a, b, contacts):
    """Rows must have degree a, columns degree b. Use b >= 3."""
    assert a >= 2 and b >= 3
    board = Board()
    ports = [[next(board.ids)]*5 for _ in asks]
    for i, clauses in enumerate(asks):
        for options in clauses:
            guard = next(board.ids)
            ports[i].append(guard)
            for j in options:
                ports[j].extend([guard, guard])

    external = board.fresh(len(contacts))
    for x, gates in zip(external, contacts):
        for gate in gates:
            ports[gate].append(x)

    def stable():
        rows = board.fresh(b)
        board.block(rows, board.fresh(a))
        return rows[0]

    marks, keys = [], {}
    base = set()
    for i, row in enumerate(ports):
        ring = board.fresh(len(row))
        marks.append(ring[0])
        base.update(ring + row)
        for j, x in enumerate(row):
            v = next(board.ids)
            belt = ring[j-1]
            if i in switches and j == 2:
                u, belt = belt, stable()
                y = next(board.ids)
                board.block([u, *[stable() for _ in range(b-2)]], [y, next(board.ids)])
                keys[i] = stable(), y
                board.cells.add(keys[i])
            board.block([belt, ring[j], x, *[stable() for _ in range(b-3)]], [v])
    for x in sorted(base-set(external)):
        for _ in range(a-2):
            board.block([x, *[stable() for _ in range(b-1)]], [next(board.ids)])
    return board.cells, [keys[i] for i in switches], marks, base, external
