"""Exclusive triangle roles, with receiver-dependent contributions.

A rule value is a role index or -1 (no receipt). The arguments are the
receiver type followed by the other two types in either order.
"""
from collections import deque
from itertools import count, product
from typing import NamedTuple


class Step(NamedTuple):
    src: tuple
    dst: tuple
    side: int
    back: bool


class Inert(NamedTuple):
    substitute: int


class Rules:
    def __init__(self, alphabet, quotas, rules):
        self.letters = list(alphabet)
        self.need = tuple(quotas)
        self.h = max(quotas)
        self.top = self.need.index(self.h)
        assert len(self.need) >= 2 and min(self.need) >= 1
        self.roles = range(len(quotas))
        self.r = {t: rules.get(t, -1) for t in product(self.letters, repeat=3)}
        for (a, b, c), j in self.r.items():
            assert self.r[a, c, b] == j and (j == -1 or j in self.roles)
        u = self.letters
        while True:
            pairs = list(product(u, repeat=2))
            p = {(a, i): {(b, c) for b, c in pairs if self.r[a, b, c] == i}
                 for a, i in product(u, self.roles)}
            keep = [a for a in u if all(p[a, i] for i in self.roles)]
            if keep == u:
                break
            u = keep
        self.u, self.views = u, p
        self.graph = {node: [] for node in p}
        for node, view in p.items():
            a, _ = node
            for b, c in sorted(view):
                for j in self.roles:
                    back = self.r[b, a, c] == j
                    if not back or self.need[j] >= 2:
                        self.graph[node].append(Step(node, (b, j), c, back))

    def path(self, start, end):
        queue, seen = deque([(start, [])]), {start}
        while queue:
            a, p = queue.popleft()
            if a == end:
                return p
            for step in self.graph[a]:
                if step.dst not in seen:
                    seen.add(step.dst)
                    queue.append((step.dst, p+[step]))

    def sink(self):
        # A smallest reachable set is a sink component.
        return min(({b for b in self.graph if self.path(a, b) is not None}
                    for a in self.graph), key=len)

    def cuts(self, s):
        a, _ = s
        for b, c in sorted(self.views[s]):
            for z in self.letters:
                if z not in self.u or (z, c) not in self.views[s]:
                    yield b, c, z

    def switch(self, role=None):
        """Return a closed walk ending in a strict step.

        The first side is the switch, the second step exits its center.
        Only the unit parity exception needs a different reduction.
        """
        if not self.u:
            return None
        sink = self.sink()
        for u in sorted(sink):
            for last in self.graph[u]:
                front = last.dst
                if last.back or (self.h > 1 and front[1] != (self.top if role is None else role)):
                    continue
                a = front[0]
                for b, c, z in self.cuts(front):
                    for j in self.roles:
                        incoming = int(self.r[c, a, b] == j)
                        alt = int(z in self.u and self.r[c, a, z] == j)
                        if incoming+alt > 1 or incoming+alt >= self.need[j]:
                            continue
                        middle = (c, j)
                        assert middle in sink
                        first = Step(front, middle, b, bool(incoming+alt))
                        second = next(e for e in self.graph[middle] if not e.back)
                        rest = self.path(second.dst, u)
                        assert rest is not None
                        return [first, second]+rest+[last], z
        assert self.h == 1 and len(self.need) == 2 and self.u == self.letters
        for u in sorted(sink):
            for last in self.graph[u]:
                front = last.dst
                a = front[0]
                for first in self.graph[front]:
                    b, j = first.dst
                    c = first.side
                    if self.r[b, a, c] != 1-j:
                        continue
                    for second in self.graph[first.dst]:
                        d, e = second.dst[0], second.side
                        for z in self.u:
                            if {self.r[z, a, c], self.r[z, d, e]} != {0, 1}:
                                rest = self.path(second.dst, u)
                                return [first, second]+rest+[last], Inert(z)
        assert self.parity()
        return None

    def parity(self):
        if not self.u or self.u != self.letters or len(self.need) != 2:
            return False
        o = self.u[0]
        bit = {a: self.r[o, a, o] for a in self.u}
        return set(bit.values()) == {0, 1} and all(
            self.r[a, b, c] in (0, 1) and
            self.r[a, b, c] == (self.r[a, o, o] ^ bit[b] ^ bit[c])
            for a, b, c in product(self.u, repeat=3))

    def unit(self):
        """Choose one missing class and a permanent alternate, or equal partitions."""
        assert self.h == 1 and self.u
        for state, view in self.views.items():
            for z in self.u:
                if all(self.views[z, j]-view for j in self.roles):
                    return 'different', state, z
        partitions = {frozenset(frozenset(self.views[a, j]) for j in self.roles)
                      for a in self.u}
        assert len(partitions) == 1
        return 'same', next(iter(self.views)), None


def pair(x, y):
    assert x != y
    return min(x, y), max(x, y)


class Host:
    def __init__(self, rules, expand=False, tags=None, role=None):
        self.rules, self.expand = rules, expand
        self.role = rules.top if role is None else role
        k = rules.need[self.role]
        self.tags = tuple(range(k)) if tags is None else tuple(tags)
        assert self.tags[0] not in self.tags[1:] and len(set(self.tags)) <= k
        self.ids = count()
        self.records, self.permanent = set(), set()
        self.edits, self.peers = {}, {}
        self.probe = None

    def new(self):
        return next(self.ids)

    def put(self, xy, a, permanent=False):
        e = (*pair(*xy), a)
        self.records.add(e)
        if permanent:
            self.permanent.add(e)
        return e

    def protect(self, x, y, a):
        # expand=False contracts only these self-supporting blocks.
        self.put((x, y), a, True)
        if not self.expand:
            return
        u = self.rules.u
        n = len(u)
        parts = []
        for i in range(3):
            block = []
            for l, r, j in product(range(n), range(n), range(self.rules.h)):
                v = (x, y)[i] if i < 2 and not (l or r or j) else self.new()
                block.append((v, l, r))
            parts.append(block)
        for i in range(3):
            shift = u.index(a) if not i else 0
            for (p, l, _), (q, _, r) in product(parts[i], parts[(i+1) % 3]):
                self.put((p, q), u[(l+r+shift) % n], True)

    def pad(self, xy, recipe, number=1):
        x, y = xy
        for _ in range(number):
            w = self.new()
            self.protect(x, w, recipe[0])
            self.protect(y, w, recipe[1])

    def node(self, xy, state, slots):
        a, i = state
        e = self.put(xy, a)
        for j, need in enumerate(self.rules.need):
            pads = need - (slots if i == j else 0)
            assert pads >= 0
            self.pad(xy, min(self.rules.views[a, j]), pads)
        return e

    def free(self, xy, a):
        if a not in self.rules.u:
            return self.put(xy, a)
        return self.node(xy, (a, 0), 0)

    def flip(self, key, x, y, b, z):
        self.free((x, y), z)
        self.edits[key] = self.free((x, y), b)
        self.peers[key] = (x, ())

    def clone(self, key):
        x, _ = self.peers[key]
        copies = tuple(self.new() for _ in range(len(self.tags)-1))
        self.peers[key] = x, copies
        for a, b, t in list(self.records):
            if x in (a, b):
                for v in copies:
                    self.put((v, b if x == a else a), t, (a, b, t) in self.permanent)

    def wire(self, source, target, steps, edit=None):
        # Each ordinary triangle slides one vertex. A controlled two-step
        # segment shares the second vertex, then leaves its own center.
        assert len(steps) >= 5 and not steps[-1].back
        assert all(e.dst == f.src for e, f in zip(steps, steps[1:]))
        path = [*source]+[self.new() for _ in range(len(steps)-3)]+list(target)
        if edit is not None:
            key, z = edit
            x, y, w = path[:3]
            mid = self.new()
            if isinstance(z, Inert):
                self.protect(mid, x, steps[0].side)
                self.put((mid, y), z.substitute)
                self.edits[key] = self.put((mid, y), steps[0].dst[0])
                self.peers[key] = (mid, ())
            else:
                self.flip(key, mid, x, steps[0].side, z)
                self.node((mid, y), steps[0].dst, 1+steps[0].back)
            self.protect(mid, w, steps[1].side)
            assert not steps[1].back
            self.clone(key)
            path = [y, w]+path[3:]
            steps = steps[2:]
            self.node(path[:2], steps[0].src, 1)
        else:
            # An ordinary path of length d uses d+2 vertices.
            path.insert(2, self.new())
        assert len(path) == len(steps)+2
        for j, step in enumerate(steps):
            x, y, w = path[j:j+3]
            self.protect(x, w, step.side)
            if j+1 < len(steps):
                self.node((y, w), step.dst, 1+step.back)

    def paths(self):
        plan, z = self.rules.switch(self.role)
        start = plan[0].src
        # The wrong substitute may give the middle record a receipt
        # absent from the true pattern. Recompute it on ordinary wires.
        first = plan[0]
        a = start[0]
        c, j = first.dst
        ordinary = [first._replace(back=self.rules.r[c, a, first.side] == j)]+plan[1:]
        return start, plan, z, ordinary

    def controlled(self, source, target, name):
        start, plan, z, ordinary = self.paths()
        front = self.new(), self.new()
        self.node(front, start, len(set(self.tags)))
        self.wire(source, front, ordinary*2)
        self.wire(front, target, plan+ordinary*2, (name, z))

    def product(self, matrix):
        start, _, _, ordinary = self.paths()
        a = start[0]
        def gate():
            e = self.new(), self.new()
            self.node(e, start, 1)
            return e
        root = gate()
        self.probe = (*root, a)
        labels = sorted({t for ij in matrix for t in enumerate(ij)})
        gates = {name: gate() for name in labels}
        for name, t in gates.items():
            p, q = (root, t) if name[0] == 0 else (t, root)
            self.controlled(p, q, name)
        for i, j in matrix:
            self.wire(gates[0, i], gates[1, j], ordinary*3)

    def unit(self, matrix, read=False):
        # For different partitions the tested side is inserted last
        # in the column-query version.
        mode, state, z = self.rules.unit()
        a, i = state
        view = self.rules.views[state]
        b, c, w = next((b, c, w) for b, c in sorted(view) for w in self.rules.u
                       if (w, c) not in view)
        h = self.new()
        labels = {s:self.new() for ij in matrix for s in enumerate(ij)}
        for side, t in labels:
            key = side, t
            x = labels[key]
            left = side == int(read and mode == 'different')
            if mode == 'different' and left:
                self.edits[key] = self.node((x, h), state, 1)
                self.put((x, h), z)
                for j in self.rules.roles:
                    self.pad((x, h), min(self.rules.views[z, j]-view))
            elif mode == 'different':
                self.flip(key, x, h, b, w)
            else:
                # All types have the very same family of classes.
                self.edits[key] = self.put((x, h), b)
                self.put((x, h), w)
                for j in self.rules.roles:
                    if j != i:
                        self.pad((x, h), min(self.rules.views[a, j]))
        for i, j in matrix:
            self.protect(labels[0, i], labels[1, j], c)
        return mode

    def circuit(self, op, l, r, raw_parity=False):
        """A feedback input and a two-input gate, including the unit branch."""
        s = self.rules
        plan = s.switch(self.role)
        if plan:
            start, _, _, ordinary = self.paths()
        else:
            start = min(s.sink())
            step = s.graph[start][0]
            ordinary = [step]+s.path(step.dst, start)

        def port(state, slots=1):
            e = self.new(), self.new()
            self.node(e, state, slots)
            return e

        def line(source, target, state=start):
            self.wire(source, target, s.path(state, start)+ordinary*5)

        root = port(start)
        answer = port(start, 2 if op == 'and' and s.h > 1 else 1)
        left, right = port(start), port(start)
        self.probe = (*answer, start[0])
        if raw_parity:
            assert not plan and s.parity()
            line(root, answer)
            b, c, z = next(s.cuts(start))
            x = self.new()
            self.put((x, root[0]), z)
            self.pad((x, root[0]), min(s.views[z, 1-s.r[z, start[0], c]]))
            self.edits[0] = self.put((x, root[0]), b)
            self.protect(x, root[1], c)
        elif plan:
            self.controlled(root, answer, 0)
        else:
            # The designated version permits other promotions.
            b, c, z = next(s.cuts(start))
            x = self.new()
            self.flip(0, x, root[0], b, z)
            self.protect(x, root[1], c)
        if op == 'and' and s.h == 1:
            a, _ = start
            b, c = min(s.views[start])
            j = next(i for i in s.roles if s.r[b, a, c] != i)
            k = next(i for i in s.roles if s.r[c, a, b] != i)
            w = self.new()
            for x, child, state in zip(answer, (left, right), ((b,j), (c,k))):
                self.node((x, w), state, 1)
                line((x, w), child, state)
        else:
            for child in (left, right):
                line(answer, child)
        for truth, t in [(l, left), (r, right)]:
            if truth:
                if raw_parity:
                    self.pad(t, min(s.views[start]))
                else:
                    line(t, root)

    def raw(self, op, l, r, copies):
        """A copy of the circuit on each center, no old bits supplied."""
        start, plan, z, path = self.paths()
        x = self.new()
        def port(state, slots):
            w = self.new()
            self.node((x, w), state, slots)
            return w
        def connect(source, target):
            u = source
            steps = path*3
            for i, edge in enumerate(steps):
                w = target if i == len(steps)-1 else port(edge.dst, 1+edge.back)
                self.protect(u, w, edge.side)
                u = w
        root = port(start, 2)
        gate = port(start, 2 if op == 'and' else 1)
        self.probe = (x, root, start[0])
        for truth in (l, r):
            child = port(start, 1)
            connect(gate, child)
            if truth:
                self.pad((x, child), min(self.rules.views[start]))
        connect(root, gate)
        v = self.new()
        self.flip(0, x, v, plan[0].side, z)
        self.protect(root, v, plan[0].dst[0])
        self.tags = tuple(range(copies+1))
        self.clone(0)
