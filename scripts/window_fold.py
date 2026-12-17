"""Fold the bilinear-query DAG into event bands. No per-event time ties
are broken by the peeling routines. An integer id t means time t//rate.
Isolated fillers are represented implicitly, except on the moving ticks.
"""
from collections import Counter, defaultdict
from itertools import combinations, count, product

from check_hub_truss import Host
from check_time_events import pair, wiring


def layout(n, matrix, q):
    size, arcs, switches = wiring(n, matrix)
    blocks = [0]*size
    for i, j in product(range(n), repeat=2):
        h = min(j, n-1-i)//q
        blocks[n+n*i+j] = blocks[n+n*n+n*j+i] = h
    assert max(Counter(blocks).values()) <= 6*n*q
    assert all(abs(blocks[x]-blocks[y]) <= 1 for x, y in arcs)
    assert all(blocks[x] == blocks[y] == 0 for x, y in switches)
    return blocks, arcs, switches


class Window:
    def __init__(self, family, k, n, matrix, q=1, rate=1, slack=0):
        assert family in ('core', 'truss') and k >= 2 and 1 <= q <= n and rate >= 1
        self.family, self.k, self.rate = family, k, rate
        self.depth, self.arcs, self.switches = layout(n, matrix, q)
        self.length = (len(self.switches)+rate-1)//rate
        self.top = 500 + 16*max(self.depth) + slack
        self.plan, self.count = {}, Counter()
        self.ids = count()
        self.old, self.options = [], []
        self.shields = set()
        if family == 'core' and k == 2:
            self.reach()
        else:
            self.clauses()
            if family == 'core':
                self.rings()
            else:
                self.rows()
        if family == 'core':
            self.core_guards()
        while len(self.old) < rate*self.length:
            e = self.new(), self.new()
            self.old.append(e)
            self.options.append((e, e))
        # Each band has B time points with rate distinct positions apiece.
        self.B = 3 + max(k*self.length, max(z for _, z in self.plan.values())//rate)
        self.D = 100*self.B
        self.width = (self.top+100)*self.B
        self.at = {e: h*self.B*rate+z for e, (h, z) in self.plan.items()}
        self.fixed = {t: e for e, t in self.at.items()}
        assert len(self.plan) == len(self.fixed)
        assert min(self.fixed) >= len(self.old) and max(self.fixed) < rate*self.width
        self.probe = self.at[self.probe]

    def new(self):
        return next(self.ids)

    def slot(self, band):
        self.count[band] += 1
        return band, self.count[band]-1

    def place(self, e, band, offset=None):
        assert e[0] < e[1] and e not in self.plan
        self.plan[e] = self.slot(band) if offset is None else (band, offset)

    def center(self, g):
        return self.top-16*self.depth[g]

    def clauses(self):
        # A site needs one live out-neighbor. Give each controlled arc a gate.
        self.ports = []
        neighbors = [[] for _ in self.depth]
        for x, y in self.arcs:
            neighbors[x].append(y)
        for x, y in self.switches:
            g = len(neighbors)
            self.depth.append(0)
            neighbors.append([y])
            self.ports.append(g)
            neighbors[x].append(g)
        self.dead = [x for x, row in enumerate(neighbors) if not row]
        self.tests = [[row] if row else [] for row in neighbors]
        assert max(map(len, neighbors)) <= 2

    def reach(self):
        self.zone = {}
        bridges = []
        for g in range(len(self.depth)):
            e = self.new(), self.new()
            bridges.append(e)
            self.place(e, self.center(g)+21)
            for x in e:
                self.zone[x] = self.center(g)
        self.probe = bridges[0]
        for a, b in [*self.arcs, *self.switches]:
            hot = (a, b) not in self.arcs
            s = 99 if self.arcs.get((a, b), 2) else -60
            left, right = self.center(a), self.center(b)
            pts = [bridges[a][1], *[self.new() for _ in range(4)], bridges[b][0]]
            for x, h in zip(pts[1:-1], [left, left, right, right]):
                self.zone[x] = h
            for i, (x, y) in enumerate(zip(pts, pts[1:])):
                e = pair(x, y)
                if hot and i == 2:
                    self.control(e)
                elif hot and i == 1:
                    self.place(e, self.top, len(self.old))
                else:
                    self.place(e, (left+s, left+21, left+21, right+21, right+s)[i])

    def control(self, e):
        self.old.append((self.new(), self.new()))
        zero = self.new(), self.new()
        self.options.append((zero, e))
        for x in zero:
            self.zone[x] = self.top

    def rings(self):
        k = self.k
        self.zone = {}
        demand = Counter(y for row in self.tests for req in row for y in req)
        free = []
        for g, row in enumerate(self.tests):
            h = self.center(g)
            size = k+len(row)+k*demand[g]
            ring = [self.new() for _ in range(2*size)]
            for x in ring:
                self.zone[x] = h
            free.append(ring[::2])
            for i, x in enumerate(ring):
                e = pair(x, ring[(i+1) % len(ring)])
                if g in self.ports and i == 0:
                    self.control(e)
                elif g in self.ports and i == 1:
                    self.place(e, self.top, len(self.old)-1)
                elif g not in self.dead or i != 0:
                    self.place(e, h+1)
                if g == i == 0:
                    self.probe = e
            for side in range(2):
                for _ in range(k-3+side):
                    z = self.new()
                    self.zone[z] = h
                    for x in ring[side::2]:
                        self.place((x, z), h+1)
        for g, row in enumerate(self.tests):
            for req in row:
                z = self.new()
                self.zone[z] = self.center(g)
                self.place((free[g].pop(), z), self.center(g)+1)
                for y in req:
                    for _ in range(k):
                        self.place((free[y].pop(), z), self.center(y)+1)
        for g, group in enumerate(free):
            assert len(group) == k
            z = self.new()
            self.zone[z] = self.center(g)
            for x in group:
                self.place((x, z), self.center(g)+1)

    def core_guards(self):
        low = set()
        for e in [*self.old, *(e for options in self.options for e in options)]:
            self.place(e, 197)
            low.update(e)
        for x in sorted(low):
            self.guard(x, 98, 1)
        for x, h in self.zone.items():
            self.guard(x, h+(22 if self.k == 2 else 4), -1)

    def guard(self, x, band, sign):
        far = self.new()
        mid = [self.new() for _ in range(self.k-2)]
        for _ in range(self.k):
            z = self.new()
            _, j = self.slot(band)
            j += self.rate
            self.place((x, z), band, j)
            self.place((far, z), band+100*sign, j+self.rate*sign)
            for y in mid:
                self.place((y, z), band+50*sign)

    def pin(self, e, k, band, block, offset=None):
        self.place(e, band, offset)
        for f in combinations([*e, *[self.new() for _ in range(k)]], 2):
            if f != e:
                self.place(f, block)

    def pad(self, e, h, gap=False):
        z = self.new()
        if gap:
            _, j = self.slot(h-96)
            self.pin((e[0], z), self.k+1, h-96, h-95, j)
            self.pin((e[1], z), self.k+1, h+4, h+6, j+self.rate)
        else:
            for x in e:
                self.pin((x, z), self.k, h+3, h+6)

    def rows(self):
        H, k = self.top, self.k
        host = Host(self.tests, self.ports+self.dead)
        self.ids = count(host.next_id)
        self.probe = host.probe[0]
        # The two helpers of a binary request live in its requester's layer.
        for g, row in enumerate(self.tests):
            for req in row:
                if len(req) == 2:
                    self.depth.extend([self.depth[g]]*2)
        assert len(self.depth) == len(host.owners)
        home = {r: self.center(g) for r, g in host.owner.items()}
        for c, (_, group) in host.columns.items():
            home[c] = home[group[0]]
            assert all(abs(home[r]-home[c]) <= 16 for r in group)
        controlled = {(0, host.ports[g]): i for i, g in enumerate(self.ports)}
        for e in sorted(host.edges):
            h = home[e[1]]
            if e in controlled:
                self.place(e, H, controlled[e])
            else:
                self.place(e, h+2)
            for _ in range(k-2):
                self.pad(e, h)
        for g in self.ports+self.dead:
            c = host.ports[g]
            self.pad((1, c), home[c])
        for i, g in enumerate(self.ports):
            c = host.ports[g]
            out, yes, no = self.new(), self.new(), self.new()
            self.old.append((0, out))
            self.options.append(((0, no), (0, yes)))
            for y in (out, yes, no):
                self.place((0, y), 300)
            for j in range(k):
                r = j*self.length*self.rate
                a = self.new()
                self.pin((0, a), k, 100, 97, i-r)
                self.pin((out, a), k, 98, 97)
                if j == 0:
                    self.pin((c, yes), k, H+1, H+6)
                    self.place((c, no), H+1)
                    z = self.new()
                    for x in (c, no):
                        self.place((x, z), H+3)
                    for e in ((0, c), (c, no)):
                        for _ in range(k+1):
                            self.pad(e, H, True)
                else:
                    z = self.new()
                    self.pin((0, z), max(k, 3), H, H+6, i+r)
                    for y in (yes, no):
                        self.pin((y, z), k, H+1, H+6)
        self.core_shields()

    def core_shields(self):
        m = max(6, self.k+2)
        groups = {(0, 10), (0, self.top+90)}
        for e, (h, _) in self.plan.items():
            if h < 200:
                band = 110
            elif h == 300:
                band = 310
            else:
                band = self.top+10-16*((self.top+7-h)//16)
                assert band-10 <= h <= band-3
            for x in e:
                groups.add((x, band))
        for x, h in sorted(groups):
            left = [x]+[self.new() for _ in range(m-1)]
            right = [self.new() for _ in range(m)]
            for e in product(left, right):
                self.place(e, h)
                self.shields.add(e)

    def frames(self, bits):
        assert len(bits) == len(self.switches)
        e = {**self.fixed, **dict(enumerate(self.old))}
        yield dict(e)
        for i, opts in enumerate(self.options):
            del e[i]
            e[self.width*self.rate+i] = opts[bits[i] if i < len(bits) else 0]
            if (i+1) % self.rate == 0:
                yield dict(e)
