"""Physical Boolean products on an invariant simple graph.

Table keys list the three record types in any order (rooted.expand).
Keys for peeling are distinct third vertices. Indices of the matrix
are taken from the nonzero entries.
"""
from collections import defaultdict, deque
from itertools import product, count

from pair_classes import classify


def unit_rule(table, alphabet):
    active = sorted(classify(table)[0])
    views = {a: {(b, c) for b, c in product(active, repeat=2)
                 if 0 in table.get((a, b, c), ())} for a in active}
    for a, z in product(active, repeat=2):
        if views[z] - views[a]:
            l, n = min(views[z] - views[a])
            for b, c in sorted(views[a]):
                for w in active:
                    if (w, c) not in views[a]:
                        return 'different', (a, z, b, w, c, l, n)
    if not active:
        return 'empty', ()
    view = views[active[0]]
    for c, d in product(active, repeat=2):
        if ((c, c) in view) != ((d, c) in view):
            return ('loop' if (c, c) in view else 'mixed'), (c, d)
    if set(alphabet) - set(active):
        return 'dummy', (active[0], min(set(alphabet) - set(active)))
    return 'universal', ()


def plans(table, alphabet):
    """Find a blocked replacement and, for feedback, an actual type walk."""
    active, _, feedback, _, _ = classify(table)
    triples = sorted(product(active, repeat=3))
    take = {row for row in triples if 0 in table.get(row, ())}
    arcs = defaultdict(list)
    for a, b, c in sorted(take):
        arcs[a].append((a, b, c, (b, a, c) in take))

    def path(s, t):
        queue = deque([(s, [])])
        seen = {s}
        while queue:
            a, prefix = queue.popleft()
            if a == t:
                return prefix
            for step in arcs[a]:
                if step[1] not in seen:
                    seen.add(step[1])
                    queue.append((step[1], prefix+[step]))

    if not active:
        return 'empty', ()
    if not feedback:
        for a, b, c in triples:
            if len(table.get((a, b, c), ())) == 3:
                for z in alphabet:
                    if (a, z, c) not in take and (c, a, z) not in take:
                        return 'grid', (a, b, c, z)
        return 'universal', ()

    strict = next(e for a in sorted(active) for e in arcs[a]
                  if not e[3] and path(e[1], a) is not None)
    tail, start = strict[:2]
    component = [a for a in sorted(active)
                 if path(start, a) is not None and path(a, start) is not None]
    if any(e[3] for a in component for e in arcs[a]):
        for a in component:
            for step in arcs[a]:
                _, b, c, mutual = step
                if not mutual:
                    continue
                for z in alphabet:
                    if (a, z, c) not in take or (z, a, c) not in take:
                        before = path(start, a)
                        walk = before+[step, (b, a, c, True)]+path(a, tail)+[strict]
                        return 'detour', (walk, len(before), z)
        raise AssertionError('missing mutual blocker')
    walk = path(start, tail)+[strict]
    return 'strict', (walk, 0, start)


class Host:
    def __init__(self, table, quota):
        self.table = table
        self.k = quota
        self.types = sorted(classify(table)[0])
        self.edges, self.permanent = set(), set()
        self.ids = count()
        self.edits, self.peers = {}, {}
        self.probe = None
        self.recipes = {a: [(b, c) for b, c in product(self.types, repeat=2)
                            if 0 in table.get((a, b, c), ())]
                        for a in self.types}

    def new(self, n):
        return tuple(next(self.ids) for _ in range(n))

    def put(self, x, y, a, permanent=False):
        e = min(x, y), max(x, y), a
        self.edges.add(e)
        if permanent:
            self.permanent.add(e)
        return e

    def protect(self, x, y, a):
        """Use a full recipe if possible. Otherwise give each part two coordinates."""
        k = self.k
        for b, c in self.recipes[a]:
            if len(self.table[a, b, c]) == 3:
                X, Y, Z = (x,)+self.new(k-1), (y,)+self.new(k-1), self.new(k)
                for S, T, d in ((X, Y, a), (X, Z, b), (Y, Z, c)):
                    for u, v in product(S, T):
                        self.put(u, v, d, True)
                return
        n = len(self.types)
        parts = []
        for i in range(3):
            block = []
            for l, r, j in product(range(n), range(n), range(k)):
                vertex = (x, y)[i] if i < 2 and not (l or r or j) else next(self.ids)
                block.append((vertex, l, r))
            parts.append(block)
        for i in range(3):
            shift = self.types.index(a) if i == 0 else 0
            for (u, l, _), (v, _, r) in product(parts[i], parts[(i+1) % 3]):
                self.put(u, v, self.types[(l+r+shift) % n], True)

    def pad(self, x, y, a, number, recipe=None):
        b, c = recipe or self.recipes[a][0]
        for w in self.new(number):
            self.protect(x, w, b)
            self.protect(y, w, c)

    def mark(self, name, x, y, a, z, copies=()):
        assert a != z
        self.edits[name] = self.put(x, y, a)
        self.put(x, y, z)
        self.peers[name] = (x, copies)

    def unit(self, matrix, rule, transpose=False):
        h = next(self.ids)
        for (side, i), x in self.labels.items():
            if rule[0] == 'different':
                a, z, b, w, _, l, n = rule[1]
                if side == int(transpose):
                    self.mark((side, i), x, h, a, z)
                    self.pad(x, h, z, 1, (l, n))
                else:
                    self.mark((side, i), x, h, b, w)
                    for f in (b, w):
                        self.pad(x, h, f, 1)
            else:
                c, d = rule[1]
                on, off = (d, c) if rule[0] == 'mixed' else (c, d)
                self.mark((side, i), x, h, on, off)
        base = rule[1][4] if rule[0] == 'different' else rule[1][0]
        for i, j in matrix:
            x, y = self.labels[0, i], self.labels[1, j]
            if rule[0] == 'different':
                self.protect(x, y, base)
            else:
                self.put(x, y, base)

    def grid(self, matrix, rule):
        k = self.k
        a, b, c, z = rule
        groups = {s: self.new(k) for s in self.labels}
        for s, h in self.labels.items():
            x, *rest = groups[s]
            self.mark(s, x, h, b, z, rest)
            for y in rest:
                self.put(y, h, b)
                self.put(y, h, z)
        for i, j in matrix:
            L, R = groups[0, i], groups[1, j]
            for x, y in product(L, R):
                self.put(x, y, c)
            for x in L:
                self.put(x, self.labels[1, j], a)
            for y in R:
                self.put(y, self.labels[0, i], a)
            for w in self.new(k-2):
                for x in L:
                    self.put(x, w, b)
                for y in R:
                    self.put(y, w, a)
        # A single fixed edge reads the OR of all row gates.
        p, q = self.new(2)
        self.probe = self.put(p, q, c)
        self.pad(p, q, c, k-1)
        for (side, i), h in self.labels.items():
            if side:
                continue
            self.put(h, p, a)
            self.protect(h, q, b)
            # Attach a complete block along the whole set of peer edges.
            Y = (p,)+self.new(k-1)
            for x, y in product(groups[0, i], Y):
                self.put(x, y, c, True)
            for w in self.new(k):
                for x in groups[0, i]:
                    self.put(x, w, b, True)
                for y in Y:
                    self.put(y, w, a, True)

    def feedback(self, matrix, rule):
        mode, (walk, cut, z) = rule
        k, start = self.k, walk[0][0]
        segments, run = [], []
        for step in walk:
            run.append(step)
            if not step[3]:
                segments.append(run)
                run = []
        assert not run
        chosen = sum(not step[3] for step in walk[:cut])
        if mode == 'strict':
            assert len(segments) >= 2
        index = cut - sum(map(len, segments[:chosen]))

        def gate():
            a, b = self.new(2)
            self.put(a, b, start)
            self.pad(a, b, start, k-1)
            return a, b

        def wire(source, target, key=None):
            chain = [(s, None) for s in segments]
            sequence = chain * 2
            if key is not None:
                if mode == 'strict':
                    sequence.append((segments[0]+segments[1], key))
                    sequence.extend(chain[2:])
                else:
                    sequence.extend((s, key if i == chosen else None)
                                    for i, s in enumerate(segments))
            sequence.extend(chain * 2)
            # Ordinary triangles slide one vertex at a time. Reserve the
            # fixed centre geometry for the interior switch only. Otherwise
            # a long final fan can put a guard on both target endpoints.
            sequence = [(part, tag) for block, tag in sequence
                        for part in ([block] if tag is not None else [[s] for s in block])]
            points = source+self.new(len(sequence)-2)+target
            for i, (steps, name) in enumerate(sequence):
                a, v, w = points[i:i+3]
                if i:
                    self.put(a, v, steps[0][0])
                    if name is None:
                        self.pad(a, v, steps[0][0], k-1-int(sequence[i-1][0][-1][3]))
                if len(steps) == 1:
                    self.protect(a, w, steps[0][2])
                    continue
                center = next(self.ids)
                previous = a
                middle = None
                for j, (_, t, side, mutual) in enumerate(steps[:-1]):
                    if j:
                        self.protect(previous, v, side)
                    else:
                        self.protect(a, center, side)
                    self.put(v, center, t)
                    self.pad(v, center, t, k-2 if mutual else k-1)
                    if name is not None and j == index:
                        middle = v, t
                        self.put(v, center, z)
                    previous = v
                    if j+2 < len(steps):
                        v = next(self.ids)
                self.protect(center, w, steps[-1][2])
                points = points[:i+1]+(v,)+points[i+2:]
                if name is not None:
                    peers = self.new(k-1)
                    for y in peers:
                        for p, q, t in list(self.edges):
                            if center in (p, q):
                                self.put(y, q if p == center else p, t, (p, q, t) in self.permanent)
                    self.mark(name, center, *middle, z, peers)

        root = gate()
        self.probe = (*root, start)
        nodes = {name: gate() for name in self.labels}
        for name, node in nodes.items():
            if name[0] == 0:
                wire(root, node, name)
            else:
                wire(node, root, name)
        for i, j in matrix:
            wire(nodes[0, i], nodes[1, j])

    def build(self, matrix, alphabet, transpose=False):
        self.labels = {(side, ij[side]): next(self.ids)
                       for ij in sorted(matrix) for side in (0, 1)}
        if self.k == 1:
            rule = unit_rule(self.table, alphabet)
            if rule[0] not in ('empty', 'universal'):
                self.unit(matrix, rule, transpose)
        else:
            rule = plans(self.table, alphabet)
            if rule[0] == 'grid':
                self.grid(matrix, rule[1])
            elif rule[0] in ('strict', 'detour'):
                self.feedback(matrix, rule)
        return rule[0]
