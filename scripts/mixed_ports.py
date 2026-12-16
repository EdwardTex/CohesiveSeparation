"""Cuts for finite paired ports. Keep the two-two worst-case exception explicit."""
from collections import Counter, defaultdict
from port_states import Rule
from type_kernel import Template, Negative, adjacency, peel
from quota_flow import Index as SourceForest


RANK = ('AC0', 'L', 'NL', 'P')


def hardest(options):
    return max(options, key=RANK.index, default='AC0')


def port_rule(k):
    """Keep both endpoint roles, including a zero reverse demand."""
    e = [(i, j) for i, row in enumerate(k) for j, w in enumerate(row) if w or k[j][i]]
    index = {p: z for z, p in enumerate(e)}
    return Rule([i for i, j in e], [index[j, i] for i, j in e], [k[i][j] for i, j in e])


def reach(nb, start):
    todo = [start]
    seen = set(todo)
    for i in todo:
        for j in nb[i] - seen:
            seen.add(j)
            todo.append(j)
    return seen


class Block:
    def __init__(self, model, types):
        k, nb = model.k, model.need
        self.types = types
        self.weight = max(max(k[i]) for i in types)
        self.out = sorted((i, j) for i in types for j in nb[i] - types)
        self.mixed = any(not k[j][i] for i in types for j in nb[i] & types)
        self.pair = len(types) == 2
        self.aux = None
        self.hard22 = False
        self.raw = None
        self.light = None
        self.member = 0
        if len(types) == 1:
            self.kind, self.cut = 'AC0', 0
        elif self.mixed:
            order = sorted(types)
            self.rule = port_rule([[k[i][j] for j in order] for i in order])
            comp, = self.rule.cycles
            self.kind = self.rule.kind(comp)
            assert self.kind in ('NL', 'P')
            self.cut = self.weight
        elif self.pair and not self.out:
            a, b = types
            p, q = sorted((k[a][b], k[b][a]))
            self.kind = 'AC0' if p == 1 else 'L' if q == 2 else 'P'
            self.cut = 0 if p == 1 else q-1
            self.hard22 = p == q == 2
        else:
            # Each outgoing request gets its own ordinary leaf type.
            order = sorted(types)+self.out
            self.code = {z: i for i, z in enumerate(order)}
            matrix = [[0]*len(order) for _ in order]
            for i in types:
                for j in nb[i]:
                    if j in types:
                        matrix[self.code[i]][self.code[j]] = k[i][j]
                    else:
                        x, y = self.code[i], self.code[i, j]
                        matrix[x][y], matrix[y][x] = k[i][j], 1
            self.aux = Template(matrix)
            self.kind, self.cut = self.aux.kind, self.aux.cut
        if self.pair and not any(model.need[h] & types for h in model.types if h not in types):
            self.raw = self.weight
            a, b = sorted(types, key=lambda i: -sum(k[i][j] for j in types))
            p, q = k[a][b], k[b][a]
            outer = max((k[i][j] for i, j in self.out), default=0)
            if q == 1:
                self.light = a, b
                self.member = max(outer, p-1 if model.need[b]-types else 0)
            elif p == q == 2 and outer < 2:
                model.tree.update(types)
                self.member = 1
            else:
                self.member = self.weight


class Matrix:
    """One undirected record per pair, with arbitrary nonnegative endpoint quotas."""
    def __init__(self, k):
        self.k = k = tuple(tuple(r) for r in k)
        self.types = range(len(k))
        assert all(len(row) == len(k) and not row[i] and all(
            isinstance(z, int) and z >= 0 for z in row) for i, row in enumerate(k))
        self.need = [{j for j, v in enumerate(row) if v} for row in k]
        self.used = set().union(*self.need)
        self.nb = [self.need[i] | {j for j in self.types if k[j][i]} for i in self.types]
        self.reach = [reach(self.need, i) for i in self.types]
        self.blocks, self.at, self.tree = [], {}, set()
        for i in self.types:
            if i in self.at:
                continue
            s = Block(self, {j for j in self.reach[i] if i in self.reach[j]})
            self.blocks.append(s)
            self.at.update(dict.fromkeys(s.types, s))
            s.below = max(max(k[j]) for j in self.reach[i])
        self.static = hardest(s.kind for s in self.blocks)
        self.global_cut = max((s.cut for s in self.blocks), default=0)
        self.matrix_cut = max((s.cut for s in self.blocks if not s.hard22), default=0)
        special = [b for b in self.blocks if b.light]
        self.light = {a for b in special for a in b.types}
        self.tracked = self.used - self.light
        self.member_lo = max([0]+[b.member for b in self.blocks if b.raw is not None]+
                             [max(k[i]) for i in self.used if self.at[i].raw is None])
        self.member_hi = max(self.member_lo, 2 if self.tree else 0)

    def classify(self, t):
        """Static, raw global, raw designated, supplied global, supplied designated, global, membership."""
        assert t >= 0
        return (self.static,
                hardest(s.kind for s in self.blocks if s.raw is None or t < s.raw),
                hardest(s.kind for s in self.blocks if s.raw is None or t < s.below),
                hardest(s.kind for s in self.blocks if t < s.cut),
                hardest(s.kind for s in self.blocks if t < s.below),
                t >= self.global_cut,
                True if t >= self.member_hi else False if t < self.member_lo else None)


class Cover:
    """Local bijection to a bipartite simple type graph. Ports are the matching shifts."""
    def __init__(self, rule):
        self.r = r = rule
        ports = [i for i in r.ports if r.k[i] or r.k[r.rev[i]]]
        self.h = max(1, len(ports))
        self.shift = {i: d for d, i in enumerate(ports)}
        self.sheets = range(2*self.h)
        types = list(dict.fromkeys(r.src))
        self.code = {(a, z): j for j, (a, z) in enumerate((a, z) for a in types for z in self.sheets)}
        k = [[0]*len(self.code) for _ in self.code]
        self.decode = {}
        for i in ports:
            for z in range(self.h):
                a, b = self.code[r.src[i], z], self.code[r.dst[i], self.move(i, z)]
                assert (a, b) not in self.decode
                self.decode[a, b], self.decode[b, a] = i, r.rev[i]
                k[a][b], k[b][a] = r.k[i], r.k[r.rev[i]]
        self.model = Matrix(k)

    def move(self, i, z):
        return (self.h + (z+self.shift[i]) % self.h if z < self.h else
                (z-self.shift[self.r.rev[i]]) % self.h)

    def copies(self, u, i, v):
        if i in self.shift:
            for z in self.sheets:
                yield self.vertex(u, z), self.vertex(v, self.move(i, z))

    def vertex(self, v, z):
        return v*len(self.sheets)+z

    def labels(self, col):
        return [self.code[a, z] for a in col for z in self.sheets]


class Shadow:
    """External targets with true bits are represented by permanently live leaves."""
    def __init__(self, block, labels, adj, live):
        self.block = s = block
        self.alias = {}
        kinds, edges = [], []

        def node(key, typ):
            self.alias[key] = len(kinds)
            kinds.append(s.code[typ])
            return self.alias[key]

        for u, a in enumerate(labels):
            if a in s.types:
                node(u, a)
        for x in list(self.alias):
            edges.extend((self.alias[x], self.alias[y]) for y in adj[x] if x < y and y in self.alias)
        # A separate complete permanent block. Its own leaf copies are padding.
        guards = [[node(('pad', i, j), z) for j in range(s.aux.member)]
                  for i, z in enumerate(s.code)]
        for i in s.aux.types:
            for j in s.aux.nb[i]:
                if i < j:
                    edges.extend((x, y) for x in guards[i] for y in guards[j])
        for a, b in s.out:
            for y in live:
                if labels[y] == b:
                    w = node((a, y), (a, b))
                    edges.append((w, guards[s.code[a]][0]))
                    edges.extend((self.alias[x], w) for x in adj[y] if labels[x] == a)
        self.index = Negative(s.aux, kinds, edges)

    def insert(self, labels, live, x, y, r):
        def key(z):
            if z is None or labels[z] in self.block.types:
                return z
            return (labels[u], z)

        u, v = (x, y) if labels[x] in self.block.types else (y, x)
        if labels[v] not in self.block.types and v not in live:
            return False
        return self.index.insert(self.alias[key(x)], self.alias[key(y)], self.alias.get(key(r)))


class Global:
    """Global report. Rebuild on positives. Negative histories keep all old bits fixed."""
    def __init__(self, rule, labels, edges):
        self.s, self.labels = rule, tuple(labels)
        self.adj = adjacency(self.labels, edges)
        self.live = peel(rule, self.labels, self.adj)
        self.shadows = {s: Shadow(s, self.labels, self.adj, self.live) for s in rule.blocks if s.aux}
        self.degree = [Counter(self.labels[y] for y in row) for row in self.adj]
        self.count = [Counter(self.labels[y] for y in row if y in self.live) for row in self.adj]

    def insert(self, x, y, rep=None):
        a, b = self.labels[x], self.labels[y]
        assert not self.s.global_cut or rep is not None
        assert b in self.s.nb[a] and y not in self.adj[x]
        self.adj[x].add(y)
        self.adj[y].add(x)
        self.degree[x][b] += 1
        self.degree[y][a] += 1
        self.count[x][b] += y in self.live
        self.count[y][a] += x in self.live
        u, v = (x, y) if self.s.k[a][b] else (y, x)
        s = self.s.at[self.labels[u]]
        if s.aux:
            ans = self.shadows[s].insert(self.labels, self.live, x, y, rep)
        elif s.mixed:
            ans = x not in self.live and rep in self.live and a in s.types
        elif s.pair:
            if s.cut:
                ans = (x not in self.live or y not in self.live)
                ans = ans and self.degree[x][b] >= self.s.k[a][b]
            else:
                w, z = (x, y) if self.s.k[b][a] == 1 else (y, x)
                ans = (x not in self.live or y not in self.live) and (
                    self.degree[w][self.labels[z]] >= self.s.k[self.labels[w]][self.labels[z]])
        else:
            c = self.labels[u]
            ans = u not in self.live and all(self.count[u][j] >= self.s.k[c][j] for j in self.s.need[c])
        if ans:
            self.__init__(self.s, self.labels, ((i, j) for i, row in enumerate(self.adj)
                                              for j in row if i < j))
        return ans


class LightPair(SourceForest):
    """No incoming arrow, internal quotas p,1. Keep eligible neighbours as forests."""
    def __init__(self, model, block, labels, adj, live):
        self.r, self.types = model, labels
        self.a, self.b = block.light
        self.kids = [[] for _ in labels]
        self.seeds = defaultdict(list)
        self.live, self.ready, self.count = set(), set(), {}
        self.outer = {a: model.need[a]-block.types for a in block.types}
        for x, a in enumerate(labels):
            if a in block.types:
                self.count[x] = Counter(labels[y] for y in adj[x] & live)
                if self.eligible(x):
                    self.ready.add(x)
                if a == self.b and x in live:
                    self.live.add(x)
        for y in self.ready:
            for x in adj[y]:
                if labels[x] in block.types:
                    self.attach(x, y)

    def eligible(self, x):
        i = self.types[x]
        return all(self.count[x][j] >= self.r.k[i][j] for j in self.outer[i])

    def names(self, x, j):
        limit = self.r.k[self.types[x]][j]
        todo = self.seeds[x, j].copy()
        result = []
        while todo and len(result) < limit:
            y, start = todo.pop()
            result.append(y)
            room = limit-len(result)-len(todo)
            todo.extend((z, 0) for z in self.kids[y][start:start+room])
        return result

    def insert(self, x, y, rep, live):
        if self.types[y] in (self.a, self.b):
            for v, w in ((x, y), (y, x)):
                if w in self.ready:
                    self.attach(v, w)
            u, v = (x, y) if self.types[x] == self.a else (y, x)
            if v in self.ready and self.query(u):
                self.live.add(v)
                self.live.update(self.names(u, self.b))
        elif y in live and x not in self.ready:
            self.count[x][self.types[y]] += 1
            if self.eligible(x):
                assert rep in self.ready
                self.ready.add(x)
                self.kids[rep].append(x)
                if self.types[x] == self.b:
                    for u in self.names(x, self.a):
                        assert self.query(u)
                        self.live.add(x)
                        self.live.update(self.names(u, self.b))

    def query(self, u):
        if self.types[u] == self.b:
            return u in self.live
        return u in self.ready and self.enough(u, self.b)


class Members(SourceForest):
    """Arbitrary histories at member_hi. No-incoming light pairs need their own index."""
    def __init__(self, rule, labels, edges):
        self.r, self.types = rule, tuple(labels)
        self.adj = adjacency(self.types, edges)
        live = peel(rule, self.types, self.adj)
        self.pairs = {s: LightPair(rule, s, labels, self.adj, live) for s in rule.blocks if s.light}
        self.live = {u for u in live if labels[u] in rule.tracked}
        self.seeds = defaultdict(list)
        self.kids = [[] for _ in self.types]
        for x, a in enumerate(self.types):
            if a not in rule.used:
                for y in self.adj[x] & self.live:
                    self.attach(x, y)

    def insert(self, x, y, rep=None):
        assert not self.r.member_hi or rep is not None
        a, b = self.types[x], self.types[y]
        assert y not in self.adj[x] and b in self.r.nb[a]
        self.adj[x].add(y)
        self.adj[y].add(x)
        if a in self.r.light:
            self.pairs[self.r.at[a]].insert(x, y, rep, self.live)
            return
        if a in self.r.tracked and x not in self.live and rep in self.live:
            self.live.add(x)
            self.kids[rep].append(x)
        for u, v in ((x, y), (y, x)):
            if self.types[u] not in self.r.used and v in self.live:
                self.attach(u, v)

    def query(self, u):
        a = self.types[u]
        if a in self.r.light:
            return self.pairs[self.r.at[a]].query(u)
        if a in self.r.tracked:
            return u in self.live
        return all(self.enough(u, b) for b in self.r.need[a])
