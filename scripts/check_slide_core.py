"""Strictly ordered clocks for reachability and threshold Core circuits."""
from collections import Counter, defaultdict, deque
from itertools import count, product

from check_caps import triangle_motifs
from check_time_events import pair, wiring


def peel(events, d, k):
    star = defaultdict(list)
    for t in events:
        for x in events[t]:
            star[x].append(t)
    live = set(events)
    support = {(t, x): sum(abs(t-u) <= d for u in star[x]) for t in events for x in events[t]}
    todo = deque(t for (t, x), c in support.items() if c < k)
    while todo:
        t = todo.popleft()
        if t not in live:
            continue
        live.remove(t)
        for x in events[t]:
            for u in star[x]:
                if u in live and abs(t-u) <= d:
                    support[u, x] -= 1
                    if support[u, x] < k:
                        todo.append(u)
    return live


class Core:
    def __init__(self, k):
        self.k = k
        self.stamps = {}
        self.next = count()
        self.bands = Counter()
        self.switch = []
        if k == 2:
            self.reach()
        else:
            self.gates()
        high = {x for e in [*self.stamps, *self.switch] for x in e}
        self.old = [(next(self.next), next(self.next)) for _ in self.switch]
        self.zeros = [(next(self.next), next(self.next)) for _ in self.switch]
        high.update(x for e in self.zeros for x in e)
        low = set()
        for x, y in self.old+self.zeros+self.switch:
            self.put((x, y), 197)
            low.update((x, y))
        for x in sorted(high):
            self.guard(x, 520 if k == 2 else 503, -1)
        for x in sorted(low):
            self.guard(x, 98, 1)
        self.B = len(self.stamps)+len(self.switch)+5
        self.D = 100*self.B
        self.window = 6*self.D
        self.fixed = {a*self.B+b: e for e, (a, b) in self.stamps.items()}
        assert len(self.fixed) == len(self.stamps)
        assert min(self.fixed) >= len(self.switch) and max(self.fixed) < self.window
        assert not list(triangle_motifs(self.stamps))

    def put(self, e, band):
        assert e[0] < e[1] and e not in self.stamps
        self.stamps[e] = band, self.bands[band]
        self.bands[band] += 1

    def guard(self, x, band, direction):
        far = next(self.next)
        middle = [next(self.next) for _ in range(self.k-2)]
        for _ in range(self.k):
            a = next(self.next)
            self.put((x, a), band)
            _, i = self.stamps[x, a]
            self.stamps[far, a] = band+100*direction, i+direction
            for b in middle:
                self.put((b, a), band+50*direction)

    def reach(self):
        n, arcs, switches = wiring(1, {(0, 0)})
        bridge = [(next(self.next), next(self.next)) for _ in range(n)]
        for e in bridge:
            self.put(e, 521)
        self.probe = bridge[0]
        for a, b in [*arcs, *switches]:
            side = arcs.get((a, b), 2)
            pts = [bridge[a][1]]+[next(self.next) for _ in range(4)]+[bridge[b][0]]
            for i, (x, y) in enumerate(zip(pts, pts[1:])):
                e = pair(x, y)
                if i == 2 and (a, b) in switches:
                    self.switch.append(e)
                else:
                    if i == 1 and (a, b) in switches:
                        self.put(e, 500)
                        continue
                    self.put(e, (440, 521, 599)[(side, 1, 2, 1, side)[i]])

    def gates(self):
        k = self.k
        # Root requires all three inputs. Each input requires the root.
        tests = [[1, 2, 3], [0], [0], [0]]
        free = []
        for g, required in enumerate(tests):
            n = k+len(required)+k*sum(g in row for row in tests)
            ring = [next(self.next) for _ in range(2*n)]
            free.append(ring[::2])
            for i, x in enumerate(ring):
                e = pair(x, ring[(i+1) % len(ring)])
                if g and not i:
                    self.switch.append(e)
                else:
                    self.put(e, 500 if g and i == 1 else 501)
            if not g:
                self.probe = ring[0], ring[1]
            for parity in range(2):
                for _ in range(k-3+parity):
                    y = next(self.next)
                    for x in ring[parity::2]:
                        self.put((x, y), 501)
        for i, row in enumerate(tests):
            for j in row:
                y = next(self.next)
                self.put((free[i].pop(), y), 501)
                for _ in range(k):
                    self.put((free[j].pop(), y), 501)
        for group in free:
            assert len(group) >= k
            y = next(self.next)
            for x in group:
                self.put((x, y), 501)

    def windows(self, bits):
        t = dict(self.fixed)
        t.update(enumerate(self.old))
        yield dict(t)
        for i, b in enumerate(bits):
            del t[i]
            t[self.window+i] = (self.switch if b else self.zeros)[i]
            yield dict(t)


def check(k):
    host = Core(k)
    d = host.D
    probe = next(t for t in host.fixed if host.fixed[t] == host.probe)
    schedules = dict()
    for bits in product((0, 1), repeat=3):
        for i, e in enumerate(host.windows(bits)):
            schedules[bits[:i]] = e
    assert all(set(e.values()) == set(host.fixed.values()) for e in schedules.values())
    # Check both sides of the guard and the actual distances to mobile events.
    radii = {0, d-1, d, d+1, host.window}
    for e in schedules.values():
        for t in e.keys()-host.fixed.keys():
            for s in host.fixed:
                if set(e[t]) & set(e[s]) and abs(t-s) <= d:
                    radii.add(abs(t-s))
    for r in sorted(radii):
        for level in range(2, k+2):
            cache = {}
            for prefix, e in schedules.items():
                s = cache[prefix] = peel(e, r, level)
                if r == d and level == k:
                    assert (probe in s) == (prefix == (1, 1, 1))
                if r > d:
                    assert len(s) == (len(e) if level <= k else 0)
                if prefix:
                    common = schedules[prefix[:-1]].keys() & e.keys()
                    change = (cache[prefix[:-1]] ^ s) & common
                    assert bool(change) == (prefix == (1, 1, 1) and level == k and r == d)
    return len(radii)*k*14


if __name__ == '__main__':
    print('PASS. Core window comparisons:', [check(k) for k in (2, 3, 4)])
