"""Semantic dependencies of event quotas and a three-part family with two thresholds."""
from itertools import combinations_with_replacement, product
from collections import defaultdict
from cover_family import Cover
from role_product import Host
from total_quota import Total


def local(rule, a):
    """Group recipes with equal masks. Enumerate only minimal accepted bags."""
    masks = defaultdict(list)
    for b, c in combinations_with_replacement(rule.u, 2):
        if mask := rule.r[a, b, c]:
            masks[mask].append((b, c))
    keys = tuple(masks)
    need = rule.need
    cap = 0
    deps = set()
    seen = set()

    def visit(v, counts):
        nonlocal cap
        if v in seen:
            return
        seen.add(v)
        missing = [j for j,k in enumerate(need) if counts[j] < k]
        if missing:
            # A minimal extension must add a witness to this role.
            j = min(missing, key=lambda i: sum(i in m for m in keys))
            for i, m in enumerate(keys):
                if j in m:
                    visit(v[:i]+(v[i]+1,)+v[i+1:],
                          tuple(n+(u in m) for u,n in enumerate(counts)))
            return
        tight = {i for i,n in enumerate(counts) if n == need[i]}
        if all(not n or m & tight for n,m in zip(v,keys)):
            cap = max(cap, max(v))
            for n, m in zip(v, keys):
                if n:
                    for pair in masks[m]:
                        deps.update(pair)

    visit((0,)*len(keys), (0,)*len(need))
    assert cap
    return cap, deps


def analyze(rule):
    info = {a: local(rule, a) for a in rule.u}
    # Strip sources, never sinks. A type called from a cycle must stay.
    rest = set(info)
    order = []
    while rest:
        incoming = set().union(*(info[a][1] for a in rest))
        strip = rest-incoming
        if not strip:
            break
        rest -= strip
        order.append(strip)
    return info, rest, order[::-1]


def family(p, q, total=None, width=None):
    T = q+1 if total is None else total
    assert 1 <= p <= q < T <= 2*q
    b = 2 if width is None else width
    while p*b*(b+1)//2 < T:
        b += 1
    assert width is None or width == b
    base = range(b)
    all_types = range(b+3)
    roles = {r:i for i,r in enumerate(combinations_with_replacement(base, 2))}
    small = set(roles.values())
    n = len(small)
    big = {n, n+1}
    table = {}
    for a,u,v in product(all_types,repeat=3):
        pair = tuple(sorted((u,v)))
        if a < b:
            table[a,u,v] = big | ({roles[pair]} if pair in roles else set())
        elif pair == ((0,0) if a == b else (0,a-1)):
            table[a,u,v] = small | {n}
        elif pair == (1,1):
            table[a,u,v] = {n+1}
    rule = Total(all_types, (p,)*n+(q,q), T, table)
    rule.b, rule.p, rule.q = b,p,q
    rule.base = Cover(base, (p,)*n, {s:{roles[tuple(sorted(s[1:]))]}
                                    for s in product(base,repeat=3)})
    return rule


class Layers(Host):
    """Base guards use b colours. Higher guards are supplied recursively."""
    def __init__(self, rule, expand=False):
        super().__init__(rule, expand, tuple(range(rule.q)), len(rule.need)-2)
        self.colors = {}
        self.cells, self.ors = {}, {}
        self.output = None

    def vertex(self, color):
        x = self.new()
        self.colors[x] = color
        return x

    def third(self, x, y):
        assert self.colors[x] != self.colors[y]
        return 3-self.colors[x]-self.colors[y]

    def protect(self, x, y, a):
        z = self.third(x,y)
        b = self.rules.b
        if a >= b and self.expand:
            self.put((x,y),a,True)
            self.supply(x,y,a,0)
            return
        # Reuse the coordinate block, recording a proper colouring of it.
        old = self.rules
        self.rules = old.base
        start = len(self.colors)
        super().protect(x,y,a)
        self.rules = old
        if self.expand:
            size = b*b*old.p
            for part, length in zip((self.colors[x],self.colors[y],z), (size-1,size-1,size)):
                for i in range(length):
                    self.colors[start] = part
                    start += 1

    def supply(self, x, y, a, slots):
        q = self.rules.q
        left = 0 if a == self.rules.b else a-1
        for u,v,count in ((left,0,q-slots), (1,1,q)):
            for _ in range(count):
                w = self.vertex(self.third(x,y))
                self.protect(x,w,u)
                self.protect(y,w,v)

    def activate(self, key, point, opposite):
        x = self.vertex(2)
        bit = key[0]
        self.protect(x,point,1-bit)
        self.edits[key] = self.put((x,point),bit)
        self.peers[key] = x, ()
        for v in opposite:
            self.protect(x,v,bit)
        self.clone(key)
        for c in self.peers[key][1]:
            self.colors[c] = 2
            self.put((c,point),bit,True)

    def build(self, matrix):
        b = self.rules.b
        rows = {i:self.vertex(0) for i in sorted({u for u,v in matrix})}
        cols = {j:self.vertex(1) for j in sorted({v for u,v in matrix})}
        y, w = self.vertex(2), self.vertex(1)
        for i,u in rows.items():
            self.activate((0,i),u,cols.values())
            self.protect(u,w,0)
            self.ors[i] = self.put((u,y),b+1)
            self.supply(u,y,b+1,1)
        for j,v in cols.items():
            self.activate((1,j),v,rows.values())
            self.protect(v,y,0)
        for i,j in matrix:
            self.cells[i,j] = self.put((rows[i],cols[j]),b)
        self.output = self.put((y,w),b+2)
        self.supply(y,w,b+2,1)


class Circuit(Layers):
    """Independent strict wires. Public pairs and all sliding steps respect three parts."""
    def __init__(self, rule, expand=False):
        super().__init__(rule, expand)
        self.tags = tuple(range(rule.p))
        self.A = (0,1)
        self.B = (1,0)
        self.C = (1,1)

    def node(self, edge, state, missing=1):
        a,d = state
        self.put(edge,a)
        for u,v in combinations_with_replacement(range(self.rules.b), 2):
            count = self.rules.p - (missing if (u,v) == (d,d) else 0)
            for _ in range(count):
                x = self.vertex(self.third(*edge))
                self.protect(edge[0],x,u)
                self.protect(edge[1],x,v)

    def gate(self, missing=1):
        edge = self.vertex(0), self.vertex(1)
        self.node(edge,self.A,missing)
        return edge

    def line(self, first, last, state):
        # Use A -> B -> A arbitrarily often. Reverse the target endpoints
        # if needed so their ordered colours occur in the sliding path.
        colors = [self.colors[v] for v in first]+[self.third(*first)]
        path = [state] if state == self.A else [state,self.A]
        path += [self.B,self.A]*3
        for _ in range(3):
            n = len(path)-1
            if colors[n%3] in (0,1) and colors[(n+1)%3] in (0,1):
                break
            path += [self.B,self.A]
        last = sorted(last, key=lambda v: self.colors[v] != colors[n%3])
        vs = [*first]+[self.vertex(colors[i%3]) for i in range(2,n)]+last
        for j, (a,d) in enumerate(path[:-1]):
            x,y,z = vs[j:j+3]
            b,r = path[j+1]
            assert b == d and (a,d) != (r,r)
            self.protect(x,z,d)
            if j+1 < n:
                self.node((y,z),path[j+1])

    def control(self, start, target):
        u,v = self.gate(self.rules.p)
        self.line(start,(u,v),self.A)
        x,w = self.vertex(2),self.vertex(0)
        self.protect(x,u,0)
        self.edits[0] = self.put((x,u),1)
        self.peers[0] = x, ()
        self.node((v,x),self.C)
        self.protect(x,w,1)
        self.node((v,w),self.B)
        self.clone(0)
        for k in self.peers[0][1]:
            self.colors[k] = 2
            self.put((k,u),1,True)
        self.line((v,w),target,self.B)

    def feedback(self, dag):
        root = self.gate()
        self.output = (*root,0)
        gates = [self.gate() for _ in dag]
        self.control(root,gates[-1])
        for j, entry in enumerate(dag):
            if isinstance(entry,bool):
                if entry:
                    self.line(gates[j],root,self.A)
                continue
            op,l,r = entry
            if op == 'or':
                for child in (l,r):
                    self.line(gates[j],gates[child],self.A)
            else:
                w = self.vertex(2)
                for v,child in zip(gates[j],(l,r)):
                    self.node((v,w),self.B)
                    self.line((v,w),gates[child],self.B)


def reconstruct(rule, present, pre, x, peer, plan):
    """One update with old bits and a promised representative. No fixed-point loop."""
    _,base,order = plan

    def lookup(edge):
        u,v,a = edge
        i,j = sorted(peer if t == x else t for t in (u,v))
        return (i,j,a) in pre

    live = {e for e in present if e[2] in base and lookup(e)}
    for layer in order:
        at = defaultdict(list)
        near = defaultdict(set)
        for u,v,b in live:
            at[u,v].append(b)
            near[u].add(v)
            near[v].add(u)
        for u,v,a in present:
            if a not in layer:
                continue
            receipts = [0]*len(rule.need)
            for z in near[u] & near[v]:
                for b in at[min(u,z),max(u,z)]:
                    for c in at[min(v,z),max(v,z)]:
                        for j in rule.r[a,b,c]:
                            receipts[j] += 1
            if all(n >= k for n,k in zip(receipts,rule.need)):
                live.add((u,v,a))
    return live
