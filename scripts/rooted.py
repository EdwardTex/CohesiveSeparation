"""Receiver-dependent support on typed uniform records.

A table row is (types, receivers) in lexicographic order of the p-subsets
of one witness. Supply one representative of each permutation orbit.
"""
from itertools import combinations, permutations, product


def expand(p, s, rows):
    """Reject inconsistent rules, including under automorphisms of a row."""
    slots = list(combinations(range(s), p))
    table = {}
    for colors, receivers in rows:
        assert len(colors) == len(slots) and set(receivers) <= set(range(len(slots)))
        for perm in permutations(range(s)):
            order = [slots.index(tuple(sorted(perm[i] for i in face))) for face in slots]
            c = tuple(colors[j] for j in order)
            a = frozenset(i for i, j in enumerate(order) if j in receivers)
            if table.setdefault(c, a) != a:
                raise ValueError("receiver rule depends on vertex names")
    return table


def classify(rows):
    """Productive palette, unit membership class and unit one-birth global class."""
    rows = [(tuple(c), set(a)) for c, a in rows if a]
    productive = {t for c, _ in rows for t in c}
    while True:
        rows = [(c, a) for c, a in rows if set(c) <= productive]
        nxt = {c[i] for c, a in rows for i in a}
        if nxt == productive:
            break
        productive = nxt
    reach = {a: {a} for a in productive}
    clauses = []
    for c, a in rows:
        for i in a:
            rest = [t for j, t in enumerate(c) if j not in a]
            reach[c[i]].update(rest)
            clauses.append((c[i], rest, len(a) > 1))
    for v in productive:
        for t in productive:
            if v in reach[t]:
                reach[t].update(reach[v])
    classes = ['AC0', 'NL', 'P']
    levels, joint = {}, set()
    for a, rest, two in clauses:
        n = sum(a in reach[b] for b in rest)
        levels[a] = max(levels.get(a, 0), min(2, n))
        if two and n:
            joint.add(a)
    single = max((levels[b] for a in joint for b in reach[a] if a in reach[b]), default=0)
    return productive, classes[max(levels.values(), default=0)], classes[single]


def fixpoint(rules, forced=()):
    live = set(forced) | set(rules)
    while True:
        nxt = set(forced) | {x for x, options in rules.items() if any(r <= live for r in options)}
        if nxt == live:
            return live
        live = nxt


def reduce_rows(rows):
    rules = {}
    for face, takes in rows:
        for x in takes:
            rules.setdefault(x, []).append(face-takes)
    return rules


def single_change(old_rows, face, takes):
    old = reduce_rows(old_rows)
    was = fixpoint(old)
    trial = fixpoint(old, takes)
    return trial-was if face-takes <= trial else set()


class Host:
    """Physical two-colour hosts for the receiver rules used in the checks."""

    def __init__(self, p, s, quota, policy):
        self.p, self.s, self.quota = p, s, quota
        self.policy = policy
        self.types = {}
        self.reserved = set()
        self.tiles = []
        self.serial = 0

    def fresh(self, n):
        self.serial += n
        return tuple(range(self.serial-n, self.serial))

    def put(self, edge, color):
        edge = tuple(sorted(edge))
        assert self.types.setdefault(edge, color) == color
        return edge

    def tile(self, parent, children, vertices, filler):
        tile = tuple(sorted(vertices))
        self.tiles.append(tile)
        for e in combinations(tile, self.p):
            if e != parent and e not in children:
                self.put(e, filler)
                self.reserved.add(e)
        return tile

    def guards(self):
        # Each part has a bit for every incident p-position. XOR all
        # incident bits. Fixed public vertices may use any assigned row.
        p, s = self.p, self.s
        slots = list(combinations(range(s), p))
        for e in sorted(self.reserved):
            pools = []
            for i in range(s):
                size = 1 << sum(i in f for f in slots)
                pool = list(self.fresh(size*self.quota))
                if i < p:
                    pool[self.types[e] if i == 0 else 0] = e[i]
                pools.append(pool)
            bits = [0]*s
            for f in slots:
                for vs in product(*(enumerate(pools[i]) for i in f)):
                    c = sum((idx >> bits[i]) & 1 for i, (idx, _) in zip(f, vs)) % 2
                    self.put(tuple(v for _, v in vs), c)
                for i in f:
                    bits[i] += 1

    def pad(self, edge, number):
        for _ in range(number):
            t = self.tile(edge, (), edge+self.fresh(self.s-self.p), 1-self.types[edge])
            if self.policy == 'majority':
                for e in [f for f in combinations(t, self.p) if f != edge][1:]:
                    self.types[e] = self.types[edge]

    def shadows(self, edit):
        for tile in self.tiles:
            if set(edit) <= set(tile):
                for v in edit:
                    w, = self.fresh(1)
                    for e in combinations(tile, self.p):
                        if v in e:
                            self.put(tuple(w if i == v else i for i in e), self.types[e])

    def copy(self, x, count):
        peers = self.fresh(count)
        for e, color in list(self.types.items()):
            if x in e:
                for v in peers:
                    self.put(tuple(v if u == x else u for u in e), color)
        return peers

    def wire(self, a, b, switch=None, t=0):
        """Alternating colours, consecutive p-windows and private extra points."""
        p, s = self.p, self.s
        length = 4*p + 4 + (self.types[a] != self.types[b])
        seq = a + self.fresh(length-p) + b
        switch_at = 2*p
        late = seq
        if switch == 'two':
            k = switch_at
            late = seq[:k]+seq[k+p-1:k+p]+seq[k:k+p-1]+seq[k+p:]
        def window(i, size):
            return (seq if i < switch_at else late)[i:i+size]
        edges = [self.put(window(i, p), (self.types[a]+i) % 2) for i in range(length+1)]
        for i, (u, v) in enumerate(zip(edges, edges[1:])):
            filler = self.types[u] if self.policy == 'majority' else self.types[v]
            tile = self.tile(u, [v], window(i, p+1)+self.fresh(s-p-1), filler)
            if i:
                self.pad(u, self.quota-1-(t if i == switch_at-(switch == 'two') else 0))
            if switch and i == switch_at:
                if switch == 'two':
                    edit = u
                else:
                    edit = next(e for e in combinations(tile, p) if e not in (u, v))
                    self.reserved.remove(edit)
                    self.pad(edit, self.quota-1)
        if switch:
            return edit
