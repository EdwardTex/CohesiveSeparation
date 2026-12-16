"""Insertion-only temporal event core. Count the event itself at each endpoint.
Times are integral, edits need not be chronological. B >= 2.  Python maps
stand for direct-address RAM tables over the polynomial domain.
"""
from collections import Counter, defaultdict


def edge(x, y, time):
    return min(x, y), max(x, y), time


def peel(events, B, radius, center=None):
    live = set(events)
    if center is not None:
        live = {e for e in live if center in e[:2]}
    while True:
        now = {e for e in live if all(
            sum(v in f[:2] and abs(e[2]-f[2]) <= radius for f in live) >= B
            for v in (e[:2] if center is None else [center]))}
        if now == live:
            return live
        live = now


def masks(times, B, radius):
    """All local core bits by a chain of Boolean relations (small B).
    A dense interval is forced. A non-dense center sees only B-2
    positions to the left or right. Accept padded length-n strings.
    """
    assert B >= 2 and times == sorted(times)
    d = B-2
    n = len(times)
    dense = {j for i in range(n-B+1) if times[i+B-1]-times[i] <= radius
             for j in range(i, i+B)}
    layers = []
    reach = [{0}]
    mod = 1 << (2*d)
    for k in range(n+d):
        j = k-d
        arcs = []
        for state in reach[-1]:
            for bit in range(2 if k < n else 1):
                w = (state << 1) + bit
                if j >= 0:
                    marked = (w >> d) & 1
                    if j in dense:
                        if not marked:
                            continue
                    elif marked and sum((w >> (k-i)) & 1
                                        for i in range(max(0, j-d), min(n, k+1))
                                        if abs(times[j]-times[i]) <= radius) < B:
                        continue
                arcs.append((state, w % mod, bit))
        layers.append(arcs)
        reach.append({y for _, y, _ in arcs})
    back = reach[-1]
    live = set()
    for k in reversed(range(n+d)):
        possible = [(x, bit) for x, y, bit in layers[k] if y in back]
        if any(bit for _, bit in possible):
            live.add(k)
        back = {x for x, _ in possible}
    return live


class Window:
    """B-1 peers suffice. Time bound on histories with no old promotion.
    An affirmative update ends this index. Rebuild before continuing.
    """
    def __init__(self, events, B, radius):
        assert B >= 2
        self.B = B
        self.radius = radius
        self.live = peel(events, B, radius)
        self.total = Counter(v for e in self.live for v in e[:2])
        self.by_time = defaultdict(list)
        self.flag = set()
        self.count = Counter()
        for e in events:
            for v in e[:2]:
                self.by_time[v, e[2]].append(e)
        for v in {v for v, _ in self.by_time}:
            for e in peel(events, B, radius, v):
                self.flag.add((v, e))
                self.count[v] += 1
        self.ended = False

    def insert(self, x, z, time, r):
        assert not self.ended
        e = edge(x, z, time)
        b = (r, edge(r, z, time)) in self.flag
        if self.count[r] > self.total[r] or self.count[r] > self.total[x]+b:
            self.ended = True
            return True
        # No previously dead event entered. Local changes at x on old
        # events would also be global, so no old x-bit needs rewriting.
        if b:
            self.live.add(e)
            self.total[x] += 1
            self.total[z] += 1
            self.flag.add((x, e))
            self.count[x] += 1
        group = self.by_time[z, time]
        assert len(group) >= self.B-1
        if len(group) < self.B:
            for f in group:
                if (z, f) not in self.flag:
                    self.flag.add((z, f))
                    self.count[z] += 1
        self.flag.add((z, e))
        self.count[z] += 1
        group.append(e)
        self.by_time[x, time].append(e)
        return False


class Member:
    """B peers, all histories. Old stars are represented by copied names."""
    def __init__(self, domain, events, B, radius):
        self.initial = peel(events, B, radius)
        self.name = {v: v for v in domain}
        self.events = set(events)

    def insert(self, x, z, time, r):
        self.name[x] = self.name[r]
        self.events.add(edge(x, z, time))

    def query(self, e):
        x, y, t = e
        return e in self.events and edge(self.name[x], self.name[y], t) in self.initial
