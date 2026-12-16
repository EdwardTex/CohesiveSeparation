"""One-way neighbour quotas. Compute the five cuts and maintain live vertices."""
from collections import defaultdict


class Quotas:
    def __init__(self, k):
        self.k = tuple(tuple(row) for row in k)
        self.n = n = len(k)
        assert n and all(len(row) == n and min(row) >= 0 for row in k)
        self.need = [{b for b,c in enumerate(row) if c} for row in k]
        self.used = set().union(*self.need)
        self.reach = [r.copy() for r in self.need]
        for a in range(n):
            for r in self.reach:
                if a in r:
                    r.update(self.reach[a])
        self.scc = [{a} | {b for b in self.reach[a] if a in self.reach[b]} for a in range(n)]
        self.cyclic = {a for a in range(n) if a in self.reach[a]}
        self.branch = {a for a in self.cyclic if any(
            sum(k[b][c] for c in self.scc[a]) >= 2 for b in self.scc[a])}
        self.down = set().union(*(self.reach[a] for a in self.cyclic))
        self.below = set().union(*(self.reach[a] for a in self.branch))
        self.g, self.d, self.m, self.gp, self.dp = (
            max((max(k[a]) for a in group),default=0)
            for group in (self.cyclic,self.down,self.used,self.branch,self.below))
        assert self.g <= self.d <= self.m and self.gp <= self.dp <= self.d

    def classify(self, peers):
        def decision(t, level, fork):
            return 'P' if t < fork else 'NL' if t < level else 'AC0'
        return (decision(0,self.d,self.dp), decision(peers,self.g,self.gp),
                decision(peers,self.d,self.dp), peers >= self.g, peers >= self.m)


def stars(types, arcs):
    out = [set() for _ in types]
    into = [set() for _ in types]
    for u,v in arcs:
        out[u].add(v)
        into[v].add(u)
    return out,into


def peel(k, types, arcs):
    live = set(range(len(types)))
    out,_ = stars(types, arcs)
    while True:
        new = {u for u in live if all(
            sum(types[v] == b for v in out[u] & live) >= gap
            for b,gap in enumerate(k[types[u]]) if gap)}
        if new == live:
            return live
        live = new


def global_bit(rule, types, pre, u, v, mark, rep, count):
    """count[u,b] counts old live out-neighbours of u of type b."""
    a,b = types[u],types[v]
    if u in pre or not rule.k[a][b]:
        return False
    if a in rule.cyclic:
        return mark == u and rep in pre
    return all(count[u,c]+int(c == b and v in pre) >= rule.k[a][c] for c in rule.need[a])


class Index:
    """A truncated traversal of a shared forest for source-type queries."""
    def __init__(self, rule, types, initial):
        self.r,self.types = rule,types
        self.live = {u for u in peel(rule.k, types, initial) if types[u] in rule.used}
        self.kids = [[] for _ in types]
        self.seeds = defaultdict(list)
        for u,v in initial:
            if types[u] not in rule.used and v in self.live:
                self.attach(u,v)

    def attach(self,u,v):
        b = self.types[v]
        rows = self.seeds[u,b]
        if len(rows) < self.r.k[self.types[u]][b]:
            rows.append((v,len(self.kids[v])))

    def insert(self,u,v,mark,rep):
        a,b = self.types[u],self.types[v]
        if not self.r.k[a][b]:
            return
        if a not in self.r.used:
            if v in self.live:
                self.attach(u,v)
        elif mark == u and u not in self.live and rep in self.live:
            self.live.add(u)
            self.kids[rep].append(u)

    def enough(self,u,b):
        limit = self.r.k[self.types[u]][b]
        todo = self.seeds[u,b].copy()
        seen = 0
        while todo:
            v,start = todo.pop()
            seen += 1
            if seen == limit:
                return True
            for j in range(start,len(self.kids[v])):
                todo.append((self.kids[v][j],0))
                if seen+len(todo) >= limit:
                    return True
        return False

    def query(self,u):
        a = self.types[u]
        if a in self.r.used:
            return u in self.live
        return all(self.enough(u,b) for b in self.r.need[a])


def recover(rule, types, arcs, pre, mark, rep):
    """Parallel schedule at t >= d. No peeling of the recursive part."""
    live = {x for x,a in enumerate(types) if a in rule.down and
            (rep if x == mark else x) in pre}
    todo = set(range(rule.n))-rule.down
    out,_ = stars(types,arcs)
    while todo:
        batch = {a for a in todo if not (rule.need[a] & todo)}
        assert batch
        live |= {u for u,a in enumerate(types) if a in batch and
                 all(sum(types[v] == b for v in out[u] & live) >= rule.k[a][b]
                     for b in rule.need[a])}
        todo -= batch
    return live


def example(g,d,m,source=1):
    """Five active types A, B, C, H, W and terminal Z."""
    assert 1 <= g <= d <= m and source > 0
    return Quotas([[g,1,1,0,0,0],
                   [1,0,0,0,0,0],
                   [0,0,0,0,0,d],
                   [0,0,0,0,source,0],
                   [0,0,0,0,0,m],
                   [0,0,0,0,0,0]])


class Graph:
    """A bipartite host, with complete permanent pools on both shores."""
    def __init__(self, rule):
        self.r = rule
        self.types,self.side = [],[]
        self.arcs,self.edits = set(),{}
        h = max(map(max,rule.k))
        self.pool = {(s,a):[self.point(a,s) for _ in range(2*h)]
                     for s in (0,1) for a in range(rule.n)}
        self.perm = set(range(len(self.side)))
        for (s,a),pool in self.pool.items():
            for i,u in enumerate(pool):
                for b,n in enumerate(self.r.k[a]):
                    for j in range(n):
                        v = self.pool[1-s,b][(i+j)% (2*h) if not s else (i+j+1)%(2*h)]
                        self.arc(u,v)

    def point(self,a,s):
        u = len(self.types)
        self.types.append(a)
        self.side.append(s)
        return u

    def arc(self,u,v):
        assert self.side[u] != self.side[v] and (v,u) not in self.arcs
        self.arcs.add((u,v))

    def fill(self,u,missing):
        for b,n in enumerate(self.r.k[self.types[u]]):
            short = missing.get(b,0)
            assert short <= n
            for v in self.pool[1-self.side[u],b][:n-short]:
                self.arc(u,v)

    def group(self,a,b,key,gate=None,other=None):
        """All but one arc from u to a private group are present."""
        u = self.point(a,0)
        q = self.r.k[a][b]
        assert q
        if gate is None:
            self.fill(u,{b:q} if other is None else {b:q,other:1})
        for i in range(q):
            x = self.point(b,1)
            if gate is None:
                self.fill(x,{})
                self.perm.add(x)
            else:
                self.fill(x,{self.types[gate]:1})
                self.arc(x,gate)
            if i:
                self.arc(u,x)
            else:
                self.edits[key] = (u,x,x)
        return u

    def query_matrix(self,h,a,b,matrix):
        relays = {i:self.group(a,b,i) for i in sorted({i for i,j in matrix})}
        tests = {}
        for j in sorted({j for i,j in matrix}):
            u = self.point(h,1)
            self.fill(u,{a:1})
            for i,c in matrix:
                if c == j:
                    self.arc(u,relays[i])
            tests[j] = u
        return tests

    def feedback(self, matrix, external):
        """A is type 0. Either A->B->A or A->Z gates each request."""
        root = self.point(0,0)
        rows = {i:self.point(0,0) for i in sorted({i for i,j in matrix})}
        for j in sorted({j for i,j in matrix}):
            if external:
                u = self.group(0,2,(1,j),other=1)
                v = self.point(1,1)
                self.arc(u,v)
                self.arc(v,root)
            else:
                u = self.group(0,1,(1,j),root)
            for i,c in matrix:
                if c == j:
                    v = self.point(1,1)
                    self.fill(v,{0:1})
                    self.arc(rows[i],v)
                    self.arc(v,u)
        for i,target in rows.items():
            if external:
                u = self.group(0,2,(0,i),other=1)
                v = self.point(1,1)
                self.arc(u,v)
                self.arc(v,target)
            else:
                u = self.group(0,1,(0,i),target)
            v = self.point(1,1)
            self.arc(root,v)
            self.arc(v,u)
        for gate in [root,*rows.values()]:
            self.fill(gate,{1:1})
        return root

    def circuit(self, dag):
        """Designated change from an acyclic C->Z edit feeding a branching SCC."""
        on = self.group(2,5,0)
        gates = [self.point(0,1) for _ in dag]
        for i,op in enumerate(dag):
            u = gates[i]
            if isinstance(op,bool):
                self.fill(u,{2:1})
                if op:
                    self.arc(u,on)
                continue
            name,l,r = op
            self.fill(u,{0:1,1:int(name == 'and')})
            for j,child in enumerate((l,r)):
                v = self.point(int(j == 1 and name == 'and'),0)
                self.fill(v,{0:1})
                self.arc(u,v)
                self.arc(v,gates[child])
        return gates[-1]


def realize(h, arcs, support, butterfly):
    """Return coloured pair records, ports, and marked guard vertices.
    support also contains every still-dormant position."""
    n = len(h.types)
    ports = []
    edges = set()

    def put(x,y,a):
        e = min(x,y), max(x,y), a
        edges.add(e)
        return e

    for u,v in support:
        put(u,v,'off')
    for u,v in arcs:
        put(u,v,'back' if h.side[u] else 'forward')
    if butterfly:
        put(n,n+1,'corner')
        for u in range(n):
            ports.append(put(u,n+1-h.side[u],'port'))
        side = h.side+[0,1,0,1,0,1]
        guards = range(n+2,n+6)
        for g in guards:
            for v,s in enumerate(side):
                if s != side[g]:
                    put(g,v,'guard')
    else:
        for u in range(n):
            ports.append(put(u,n,'port'))
        guards = range(n+1,n+4)
        for g in guards:
            for v in range(n+4):
                if v != g:
                    put(g,v,'guard')
    return edges,ports,set(guards)
