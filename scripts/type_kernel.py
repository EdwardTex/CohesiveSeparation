"""Connected simple type graphs with two positive, possibly unequal quotas per edge."""
from collections import Counter
from itertools import combinations
from star_quotas import Scores


class Template:
    def __init__(self, k):
        self.k = k = tuple(tuple(row) for row in k)
        self.types = range(len(k))
        assert len(k) >= 3 and all(len(row) == len(k) for row in k)
        self.nb = {i: {j for j in self.types if k[i][j]} for i in self.types}
        assert all(isinstance(w, int) and w >= 0 and bool(w) == bool(k[j][i])
                   and (not w or i != j) for i in self.types for j, w in enumerate(k[i]))
        assert len(self.orient({0})) == len(k)
        self.member = max(map(max, k))
        c = set(self.types)
        while True:
            drop = {i for i in c if sum(k[i][j] for j in self.nb[i] & c) < 2}
            if not drop:
                break
            c -= drop
        self.core = c
        self.inner = {i for i in c if len(self.nb[i] & c) > 1}
        self.batch = None
        if c:
            self.root = None
            self.parent = self.orient(c)
            tight = all(sum(k[i][j] for j in self.nb[i] & c) == 2 for i in c)
            self.kind = ('L' if len(c) == 2 else 'NL') if tight else 'P'
            self.cut = max(k[i][j] - int(len(self.inner) <= 1 and i in c - self.inner and j in c)
                           for i in self.types for j in self.nb[i])
        else:
            self.kind = 'AC0'
            options = []
            for r in self.types:
                par = self.orient({r})
                if any(k[i][p] > 1 for i, p in par.items() if i != r):
                    continue
                below = max((k[p][i] for i, p in par.items() if p != r and i != r), default=0)
                moving = {i for i in self.nb[r] if len(self.nb[i]) > 1}
                half = max((k[r][i] // 2 for i in moving), default=0)
                cross = max((min(k[r][i], k[r][j]) for i in moving
                             for j in moving - {i}), default=0)
                options.append((max(below, half, cross), r))
            self.cut, self.root = min(options)
            self.parent = self.orient({self.root})
            for i in self.nb[self.root]:
                if len(self.nb[i]) > 1 and k[self.root][i] > self.cut:
                    assert self.batch is None
                    self.batch = i
        self.children = {i: {j for j in self.nb[i] if self.parent[j] == i}
                         for i in self.types}

    def orient(self, starts):
        todo = list(starts)
        p = dict.fromkeys(todo)
        for i in todo:
            for j in self.nb[i] - p.keys():
                p[j] = i
                todo.append(j)
        return p

    def parallel(self, t, supplied=False, designated=False):
        if supplied and t >= (self.member if designated else self.cut):
            return 'AC0'
        return self.kind


def adjacency(labels, edges):
    a = [set() for _ in labels]
    for x, y in edges:
        assert x != y and y not in a[x]
        a[x].add(y)
        a[y].add(x)
    return a


def peel(s, labels, adj):
    live = set(range(len(labels)))
    while True:
        keep = set()
        for x in live:
            counts = Counter(labels[y] for y in adj[x] & live)
            if all(counts[j] >= s.k[labels[x]][j] for j in s.nb[labels[x]]):
                keep.add(x)
        if live == keep:
            return live
        live = keep


class Batch(Scores):
    """Ready columns form a forest. Each explicit row entry saves a suffix offset."""

    def __init__(self, g):
        self.g, self.p = g, g.s.k[g.s.root][g.s.batch]
        rows = [x for x, i in enumerate(g.labels) if i == g.s.root]
        self.dead = {x for x in rows if g.ready(x) and x not in g.live}
        self.base = {x: [] for x in rows}
        self.links = [[] for _ in g.row]
        self.arg, self.score = [None]*len(g.row), [0]*len(g.row)
        self.hits = set()
        for x in rows:
            for y in g.row[x]:
                if g.labels[y] == g.s.batch:
                    self.note(x, y)
            if x in self.dead:
                self.refresh(x, self.near(x))

    def note(self, x, y):
        if x in self.g.live:
            self.hits.add(y)
        if self.g.ready(y) and len(self.base[x]) < self.p:
            self.base[x].append((y, len(self.links[y])))

    def near(self, x):
        todo = list(self.base[x])
        for y, start in todo:
            # Each younger child copied this row. Stop at saturation.
            for z in self.links[y][start:start+self.p-len(todo)]:
                todo.append((z, 0))
            if len(todo) == self.p:
                break
        return {y for y, _ in todo}

    def admit(self, x):
        """Also handle a point increment on an already admitted dead row."""
        a = self.near(x)
        if len(a) >= self.p:
            return True
        self.dead.add(x)
        self.refresh(x, a)
        return False

    def activate(self, y, rep):
        if y in self.hits:
            return True
        # The named ready peer supplies a sample even for a previously inactive row.
        z = self.arg[rep]
        if z is not None:
            return self.batch(y, rep, z)
        self.links[rep].append(y)
        return False



class Negative:
    """Exact yes/no index. Rebuild on a hit. The caller supplies the peer promise.

    This reference implementation uses hashing. Polynomial direct addressing
    gives worst-case dictionary accesses in the model of the theorem.
    """
    def __init__(self, s, labels, edges):
        self.s, self.labels = s, tuple(labels)
        self.row = self.col = adjacency(self.labels, edges)
        self.live = peel(s, self.labels, self.row)
        self.count = [Counter() for _ in self.row]
        self.lists = [{} for _ in self.row]
        for i in reversed(s.parent):
            for x, a in enumerate(self.labels):
                if a == i:
                    self.count[x].update(self.labels[y] for y in self.row[x]
                                         if self.labels[y] in s.children[i] and self.ready(y))
        self.batch = Batch(self) if s.batch is not None else None
        for x, i in enumerate(self.labels):
            if self.track(i) and self.ready(x):
                for y in self.row[x]:
                    if self.labels[y] in s.core and self.ready(y):
                        self.append(x, y)

    def track(self, i):
        return i in self.s.core and (len(self.s.core) == 2 or i in self.s.inner)

    def ready(self, x):
        i, s = self.labels[x], self.s
        return all(self.count[x][j] >= s.k[i][j] for j in s.children[i] if j != s.batch)

    def append(self, x, y):
        i, j = self.labels[x], self.labels[y]
        a = self.lists[x].setdefault(j, [])
        if len(a) < self.s.k[i][j]:
            a.append(y)

    def full(self, x):
        i, s = self.labels[x], self.s
        return all(len(self.lists[x].get(j, ())) == s.k[i][j] for j in s.nb[i] & s.core)

    def insert(self, x, y, rep=None):
        """x is the marked endpoint. The promise is for the graph after insertion."""
        assert not self.s.cut or rep is not None
        assert y not in self.row[x] and self.labels[y] in self.s.nb[self.labels[x]]
        self.row[x].add(y)
        self.row[y].add(x)
        ans = self.report(x, y, rep)
        if ans:
            self.__init__(self.s, self.labels,
                          ((i, j) for i, xs in enumerate(self.row) for j in xs if i < j))
        return ans

    def report(self, x, y, rep):
        s = self.s
        i, j = self.labels[x], self.labels[y]
        new = x not in self.live or y not in self.live
        if s.cut == s.member:
            return x not in self.live and rep in self.live
        if i in s.core and j in s.core:
            if self.ready(x) and self.ready(y):
                for v, w in ((x, y), (y, x)):
                    if self.track(self.labels[v]):
                        self.append(v, w)
                if self.track(i):
                    return new and self.full(x)
            return x not in self.live and rep in self.live

        # Orient this tree edge from parent u to child v.
        u, v = (x, y) if s.parent[j] == i else (y, x)
        a, b = self.labels[u], self.labels[v]
        if b == s.batch:
            self.batch.note(u, v)
            if not self.ready(u) or not self.ready(v):
                return False
            if u in self.live:
                return v not in self.live
            return self.batch.admit(u)
        was = self.ready(u)
        if self.ready(v):
            self.count[u][b] += 1
        turns = not was and self.ready(u)
        if a == s.root:
            if self.batch:
                return self.batch.admit(u) if turns else x not in self.live and rep in self.live
            return new and self.ready(u) and self.ready(v)
        if turns:
            assert x == u
            if a == s.batch:
                return self.batch.activate(u, rep)
            if self.track(a):
                self.lists[u] = {c: list(z) for c, z in self.lists[rep].items()}
                if self.full(u):
                    return True
                if len(s.core) == 2:
                    for z in self.lists[u].values():
                        for w in z:
                            self.append(w, u)
                return False
        return x not in self.live and rep in self.live


def positions(s):
    if s.core:
        raise ValueError("recursive template")
    slots = [(None, s.root)]
    for x, (_, a) in enumerate(slots):
        for b in sorted(s.children[a]):
            slots.extend([(x, b)] * s.k[a][b])
    return slots


def cliques(s, labels, adj, edit=None):
    """Ordered position cliques. Split by the exact set of slots using the edit."""
    pos = positions(s)
    kids = [[] for _ in pos]
    for j, (i, b) in enumerate(pos[1:], 1):
        kids[i].append(j)
    if edit is not None:
        u, v = edit
        if v not in adj[u]:
            return
        if s.parent[labels[u]] == labels[v]:
            u, v = v, u
    possible = [] if edit is None else [i for i, (_, a) in enumerate(pos) if a == labels[v]]

    def choices(groups):
        # At most width-1 entries can be forbidden on any large list.
        width = len(groups)
        order = sorted(groups, key=lambda i: len(groups[i]))

        def extend(i, used, values):
            if i == width:
                yield values
                return
            slot = order[i]
            for z in groups[slot]:
                if z not in used:
                    yield from extend(i+1, used | {z}, values | {slot: z})
        return extend(0, set(), {})

    def exact(pins):
        plans = [{} for _ in pos]
        for i in reversed(range(len(pos))):
            for x, a in enumerate(labels):
                if a != pos[i][1]:
                    continue
                groups = {j: [z for z in adj[x] if z in plans[j] and
                              (edit is None or (((x, z) == (u, v)) == (j in pins)))]
                          for j in kids[i]}
                if next(choices(groups), None) is not None:
                    plans[i][x] = groups

        def grow(i, chosen):
            if i == len(pos):
                yield tuple(chosen[j] for j in range(len(pos)))
                return
            for xs in choices(plans[i][chosen[i]]):
                yield from grow(i+1, chosen | xs)
        for r in plans[0]:
            yield from grow(0, {0: r})

    if edit is None:
        yield from exact(set())
    else:
        for n in range(1, len(possible)+1):
            for pins in combinations(possible, n):
                yield from exact(set(pins))
