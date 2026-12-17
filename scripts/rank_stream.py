"""Polynomial workspace for cumulative fixed-rank enumeration.

The stream can answer seen(Y) at every yield without a table of past
answers. A shortcut is an entire completed local stream, recorded by
its parent and extension vertex. Python uses recursion for the DFS.
"""


from enumerate_delta import greedy, maximal


def reaches(stream, cap):
    # cap may exceed the largest machine index.
    for i, _ in enumerate(stream, 1):
        if i >= cap:
            return True
    return False


class RankStream:
    def __init__(self, vertices, bans, rank, required=frozenset()):
        self.domain = frozenset(vertices)
        self.required = frozenset(required)
        self.rank = rank
        if rank < 1:
            raise ValueError("positive rank required")
        rows = {frozenset(e)-self.required for e in bans if e <= self.domain}
        if any(len(e) > rank for e in rows):
            raise ValueError("rank exceeded")
        self.empty = not self.required <= self.domain or frozenset() in rows
        self.V = self.domain-self.required-{next(iter(e)) for e in rows if len(e) == 1}
        self.H = {e for e in rows if e <= self.V}
        self.order = sorted(self.V)
        self.path = []  # (parent, z, link stream), only on the active DFS path
        self.finished = []
        self.running = None
        self.count = 0
        self.done = False
        self.it = self._run()

    def __iter__(self):
        return self

    def __next__(self):
        return next(self.it)

    def safe(self, X):
        return not any(e <= X for e in self.H)

    def link(self, S, z):
        return RankStream(S, [e-{z} for e in self.H if z in e and e-{z} <= S],
                          self.rank-1)

    def _image(self, U, S, z):
        A = U & S
        return (z in U and maximal(lambda X: self.safe(X | {z}), S, A)
                and greedy(self.safe, self.order, A | {z}) == U)

    def _regular(self, U):
        # Recover U's canonical ancestors. Stop at the first distinct child.
        depth = len(self.path)
        if depth == 0:
            return not self.order and self.count > 0
        # Compare top down. Two paths cannot merge after diverging.
        ancestors = [U]
        for i in range(len(self.order)-1, depth-1, -1):
            old = self.order[:i]
            ancestors[0] = greedy(self.safe, old, ancestors[0] & set(old))
        for i in range(depth-1, 0, -1):
            old = self.order[:i]
            ancestors.append(greedy(self.safe, old, ancestors[-1] & set(old)))
        for i, (_, z, stream) in enumerate(self.path):
            child = ancestors[depth-1-i]
            if i+1 < depth and child == self.path[i+1][0]:
                continue
            if stream is None:  # no child has been visited yet
                return False
            return z not in child or stream.seen(child-{z})
        return False

    def _prior(self, U):
        return self._regular(U) or any(self._image(U, S, z) for S, z in self.finished)

    def seen(self, Y):
        if self.empty or not self.required <= Y or not Y-self.required <= self.V:
            return False
        U = Y-self.required
        if not maximal(self.safe, self.V, U):
            return False
        if self.done or self.rank == 1:
            return self.count > 0
        if self.running is not None:
            S, z, stream = self.running
            if self._image(U, S, z) and stream.seen(U & S):
                return True
        return self._prior(U)

    def _walk(self, S, i):
        if i == len(self.order):
            if not any(self._image(S, A, x) for A, x in self.finished):
                self.count += 1
                yield S | self.required
            return
        z = self.order[i]
        self.path.append((S, z, None))
        if self.rank >= 3:
            cap = 2*(self.count+1)
            if reaches(self.link(S, z), cap):
                stream = self.link(S, z)
                self.running = (S, z, stream)
                for A in stream:
                    U = greedy(self.safe, self.order, A | {z})
                    if not self._prior(U):
                        self.count += 1
                        yield U | self.required
                self.running = None
                self.finished.append((S, z))
        stream = self.link(S, z)
        self.path[-1] = (S, z, stream)
        old = self.order[:i]
        if not self.safe(S | {z}):
            yield from self._walk(S, i+1)
        for A in stream:
            child = A | {z}
            if maximal(self.safe, set(old) | {z}, child) and greedy(self.safe, old, A) == S:
                yield from self._walk(child, i+1)
        self.path.pop()

    def _run(self):
        if not self.empty:
            if self.rank == 1:
                self.count = 1
                yield self.required | self.V
            else:
                yield from self._walk(frozenset(), 0)
        self.done = True


def bounded_rows(A, H):
    """Canonical prefix tree on a direct host. Polynomial delay for fixed d."""
    from itertools import combinations
    from enumerate_delta import prefix

    def ok(X):
        return not any(e <= X for e in H)

    def local(S, x):
        yield S
        near = sorted(S & set().union(*(e for e in H if x in e)))
        for i in range(len(near)+1):
            for deleted in combinations(near, i):
                child = (S-set(deleted)) | {x}
                if ok(child):
                    yield child

    return prefix(A, ok, local)


class JointStream:
    """Signed endpoint changes. State is independent of the number of answers."""
    def __init__(self, vertices, rank, old, new):
        from masked_pairs import minimal, visible
        self.V = frozenset(vertices)
        self.order = sorted(self.V)
        self.rank = rank
        self.H = [minimal(self.V, rank, h) for h in (old, new)]
        self.tasks = [(i, e) for i in (0, 1)
                      for e in sorted(visible(self.H[1-i], self.H[i]), key=sorted)]
        self.finished = []
        self.count = 0

    def safe(self, i, S):
        return not any(e <= S for e in self.H[i])

    def task(self, i, U):
        return next(j for j, (side, e) in enumerate(self.tasks) if side == i and e <= U)

    def direct(self):
        for j, (i, e) in enumerate(self.tasks):
            stream = RankStream(self.V, self.H[i], self.rank, e)
            for T in stream:
                if self.task(i, T) == j:
                    yield i, T, j, stream

    def _rows(self, i, A):
        return bounded_rows(A, [e for e in self.H[i] if e <= A])

    def _covered(self, i, U):
        p = lambda s: self.safe(i, s)
        return any(i == side and maximal(p, A, A & U)
                   and greedy(p, self.order, A & U) == U for side, A in self.finished)

    def _images(self, i, A):
        p = lambda s: self.safe(i, s)
        q = lambda s: self.safe(1-i, s)
        for X in self._rows(i, A):
            U = greedy(p, self.order, X)
            if not maximal(q, self.V, U):
                yield U

    def __iter__(self):
        self.finished = []
        self.count = 0
        for i, T, _, _ in self.direct():
            self.count += 1
            yield '-+'[i], T

        for side, T, j, stream in self.direct():
            i = 1-side
            q = lambda s: self.safe(side, s)
            order = sorted(T)
            for end in range(len(T)+1):
                A = frozenset(order[:end])
                if not reaches(self._images(i, A), 2*(self.count+1)):
                    continue
                for U in self._images(i, A):
                    if not q(U) or self._covered(i, U):
                        continue
                    owner = greedy(q, self.order, U)
                    index = self.task(side, owner)
                    if index < j or (index == j and owner != T and stream.seen(owner)):
                        continue
                    self.count += 1
                    yield '-+'[i], U
                self.finished.append((i, A))
            # The canonical owner check alone suffices between ordinary scans.
            p = lambda s: self.safe(i, s)
            for U in self._rows(i, T):
                if (maximal(p, self.V, U) and greedy(q, self.order, U) == T
                        and not self._covered(i, U)):
                    self.count += 1
                    yield '-+'[i], U
