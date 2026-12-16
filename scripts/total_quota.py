"""Triangle quotas with a total count and separate role requirements.

The last demand is the total. A full pair carries every productive type.
All constructions use real triangles and fresh guard vertices.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product

from cover_family import Cover, CoverHost


class Total(Cover):
    def __init__(self, letters, quotas, total, receipts):
        self.total = total
        self.lower = tuple(quotas)
        self.maximum = max(quotas)
        self.mass = sum(quotas)
        self.index = len(quotas)
        self.bound = self.maximum + max(0, total-self.mass)
        table = {p: set(receipts.get(p, ())) | {self.index}
                 for p in product(letters, repeat=3)}
        super().__init__(letters, (*quotas, total), table)
        assert self.u and not self.complete
        self.partition = all(len(self.r[p]) == 2 for p in product(self.u, repeat=3))

    def certify(self):
        """Finite antichain for event keys. Return whether all relays exist."""
        if hasattr(self, 'pairs'):
            return self.ready
        recipes = list(combinations_with_replacement(self.u, 2))
        self.pairs, self.limit, self.basis = {}, 0, {}
        for a in self.u:
            masks = {p: self.r[(a,)+p]-{self.index} for p in recipes}
            self.basis[a] = []
            for size in range(self.total, max(self.mass, self.total)+1):
                for bag in combinations_with_replacement(recipes, size):
                    counts = Counter(i for p in bag for i in masks[p])
                    if any(counts[i] < k for i,k in enumerate(self.lower)):
                        continue
                    if size > self.total and any(
                            all(counts[i] > self.lower[i] for i in masks[p]) for p in bag):
                        continue
                    self.basis[a].append(bag)
                    for p,n in Counter(bag).items():
                        if n > self.limit:
                            self.limit = n
                            self.front = a, p, tuple(q for q in bag if q != p)
                    for p,q in combinations(bag,2):
                        self.pairs.setdefault((a,p,q), bag)
        self.ready = self.total >= 3 and all(
            (a,p,q) in self.pairs for a in self.u
            for p,q in combinations_with_replacement(recipes,2))
        if self.partition:
            assert self.bound == self.limit
            if self.total > self.mass:
                assert self.ready
        return self.ready

    def fill(self, a, p, q):
        p,q = sorted((tuple(sorted(p)), tuple(sorted(q))))
        rest = list(self.pairs[a,p,q])
        rest.remove(p)
        rest.remove(q)
        return rest


class TotalHost(CoverHost):
    def __init__(self, rule, events, expand=False):
        super().__init__(rule, expand)
        self.events = events
        if events:
            assert rule.certify()
        else:
            assert rule.total > rule.maximum
        self.tags = tuple(range(rule.limit if events else rule.total))
        self.guarded = set()

    def paths(self):
        r = self.rules
        start = min(r.sink())
        first = r.graph[start][0]
        cycle = [first]+r.path(first.dst, start)
        return start, first, None, cycle*5

    def controlled(self, source, target, name):
        if self.events:
            self.event_wire(source, target, name)
        else:
            self.point_wire(source, target, name)

    def full(self, a, b, guard=False):
        for u in self.rules.u:
            if guard:
                self.protect(a, b, u)
            else:
                self.put((a, b), u)

    def all_pads(self, x, u, n):
        for _ in range(n):
            p = self.new()
            self.full(x, p, True)
            self.full(u, p, True)

    def point_wire(self, source, target, name):
        r = self.rules
        start, step, _, cycle = self.paths()
        left = (self.new(), self.new())
        right = (self.new(), self.new())
        self.node(left, start)
        self.node(right, step.dst)
        self.wire(source, left, cycle)
        self.wire(right, target, r.path(step.dst, start)+cycle)

        # Along the marked star the successive outside points are
        # left[0], f, d, y, w, v, right[1]. Only yw is a shared unguarded base.
        x, d, y, w = [self.new() for _ in range(4)]
        f, v = left[1], right[0]
        self.node((x, f), step.dst)
        self.protect(x, left[0], step.side)
        b, c, z = next((b,c,z) for b,c,z in r.cuts(step.dst) if z in r.u)
        self.protect(f, d, c)
        self.put((x, d), z)
        self.edits[name] = self.put((x, d), b)
        self.peers[name] = x, ()
        self.full(d, y, True)
        self.full(x, y)
        self.full(y, w)
        self.full(x, w)
        self.full(w, v, True)
        self.put((x, v), start[0])
        self.protect(x, right[1], step.side)
        for u in (d,y,w,v):
            self.all_pads(x, u, r.total-2)
        self.clone(name)

    def relay(self, xy, a, p, q):
        self.put(xy, a)
        for recipe in self.rules.fill(a,p,q):
            self.pad(xy,recipe)

    def chain(self, source, target, start, end, last):
        """The first step pays start. The last has a prescribed contact at end."""
        r = self.rules
        points = [*source]+[self.new() for _ in range(5)]+list(target)
        n = len(points)-2
        tip, side = min(r.views[start])
        types = [start[0],tip]+[r.u[0]]*(n-3)+[last[0],end]
        sides = [side]+[r.u[0]]*(n-2)+[last[1]]
        for i,q in enumerate(sides):
            self.protect(points[i], points[i+2], q)
        for i in range(1,n):
            self.relay(points[i:i+2], types[i], (types[i-1], sides[i-1]),
                       (types[i+1], sides[i]))

    def event_wire(self, source, target, name):
        r = self.rules
        start = self.paths()[0]
        a, (h,m), other = r.front
        u, v, x, w, d, y, p = [self.new() for _ in range(7)]
        self.chain(source, (u,v), start, a, other[0])
        self.put((u,v), a)
        for recipe in other[1:]:
            self.pad((u,v), recipe)
        # Exit through vy without paying its missing class.
        dest, side = r.u[0],r.u[0]
        q = next(q for f,q in r.local[dest].items() if (m,side) not in f)
        self.node((v,y), (dest,q))
        self.protect(x,y,side)
        last = next(t for t in product(r.u, repeat=2) if t not in r.views[start])
        self.chain((v,y), target, (dest,q), start[0], last)
        self.relay((x,v), m, (a,h), (dest,side))
        # The triangle at d gives two distinct events. One more contact
        # is exposed to the left via the private spoke xp.
        g,l = r.u[0],r.u[0]
        j = next(iter(r.local[g].values()))
        b,c,z = next((b,c,z) for b,c,z in r.cuts((g,j)) if z in r.u)
        rest = r.fill(g,(b,c),(z,c))
        mid, t = rest[0]
        self.put((x,w), g)
        for recipe in rest[1:]:
            self.pad((x,w), recipe)
        self.protect(u,p,l)
        self.protect(p,w,t)
        self.relay((x,u), h, (a,m), (mid,l))
        self.relay((x,p), mid, (h,l), (g,t))
        self.protect(w,d,c)
        self.flip(name,x,d,b,z)
        self.clone(name)
        # The old substitute and the true type at every peer are free.
        self.guarded.update(e for e in self.records if d in e[:2] and
                            (set(e[:2])-{d}) <= {x,*self.peers[name][1]})
