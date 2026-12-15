"""Unit-rate time windows. Enumerate triples from raw timestamped events.
Skip isolated clock fillers, which occur in no witness. No pair is collapsed.
"""
from collections import Counter, defaultdict
from itertools import combinations, product

from check_caps import labels, triangle_motifs
from check_hub_truss import Host
from check_time_events import pair


class Clock:
    def __init__(self, k, tests):
        self.k = k
        self.m = m = max(max(t) for t in tests)
        h = self.h = Host([tests]+[[[0]] for _ in range(m)], range(1, m+1))
        self.new = h.new
        self.counter, self.fixed = Counter(), {}
        ports = {pair(0, h.ports[i+1]): i for i in range(m)}
        self.base = set(h.edges)
        for e in sorted(self.base):
            stamp = (500, ports[e]) if e in ports else self.slot(502)
            self.put(e, stamp)
            for _ in range(k-2):
                self.pad(e)
        self.old, self.options = [], []
        for i in range(m):
            c = h.ports[i+1]
            self.pad((1, c))
            out, yes, no = self.new(), self.new(), self.new()
            self.old.append((0, out))
            self.options.append(((0, no), (0, yes)))
            for y in (out, yes, no):
                self.put((0, y), self.slot(300))
            for j in range(k):
                a = self.new()
                self.pin((0, a), k, (100, i-j*m), 97)
                self.pin((out, a), k, self.slot(98), 97)
                if j == 0:
                    self.pin((c, yes), k, self.slot(501))
                    f = (c, no)
                    self.put(f, self.slot(501))
                    # One private triangle, its two sides die at threshold 2.
                    v = self.new()
                    for x in f:
                        self.put((x, v), self.slot(503))
                    for e in (f, (0, c)):
                        for _ in range(k+1):
                            self.pad(e, guard=True)
                else:
                    a = self.new()
                    self.pin((0, a), max(k, 3), (500, i+j*m))
                    for y in (yes, no):
                        self.pin((y, a), k, self.slot(501))
        self.B = max(max(self.counter.values()), k*m)+2
        self.D = 100*self.B
        self.width = 6*self.D
        self.fixed = {e: a*self.B+b for e, (a, b) in self.fixed.items()}
        assert len(set(self.fixed.values())) == len(self.fixed)
        assert min(self.fixed.values()) >= m and max(self.fixed.values()) < self.width

    def slot(self, band):
        self.counter[band] += 1
        return band, self.counter[band]-1

    def put(self, e, stamp):
        assert e[0] < e[1] and e not in self.fixed
        self.fixed[e] = stamp

    def pin(self, e, level, stamp, band=506):
        self.put(e, stamp)
        for f in combinations([*e] + [self.new() for _ in range(level)], 2):
            if f != e:
                self.put(f, self.slot(band))

    def pad(self, e, guard=False):
        a = self.new()
        if guard:
            _, i = self.slot(404)
            self.pin((e[0], a), self.k+1, (404, i), 405)
            self.pin((e[1], a), self.k+1, (504, i+1))
        else:
            for x in e:
                self.pin((x, a), self.k, self.slot(503))

    def windows(self, bits):
        events = {t: e for e, t in self.fixed.items()}
        events.update(enumerate(self.old))
        events.update((i+self.width, self.options[i][bit]) for i, bit in enumerate(bits))
        for i in range(self.m+1):
            yield {t: e for t, e in events.items() if i <= t < i+self.width}


def triples(events):
    by_pair = defaultdict(list)
    for t, e in events.items():
        by_pair[e].append(t)
    return [(max(t)-min(t), frozenset(t)) for f in triangle_motifs(by_pair)
            for t in product(*(by_pair[e] for e in f))]


def check(k, tests):
    clock = Clock(k, tests)
    d, m = clock.D, clock.m
    probe = clock.fixed[clock.h.probe[0]]
    cases = 0
    cache = {}
    for bits in product((0, 1), repeat=m):
        prev = None
        for i, events in enumerate(clock.windows(bits)):
            key = bits[:i]
            if key not in cache:
                ts = triples(events)
                # No mobile event has a triangle below this range. Above it,
                # check every distinct snapshot of the full incidence graph.
                radii = {s for s, _ in ts if s >= d-(k-1)*m} | {0, d-1, d, d+1}
                tables = {r: labels(events, [f for s, f in ts if s <= r]) for r in radii}
                cache[key] = ts, tables
            ts, tables = cache[key]
            truth = all(any(j <= i and bits[j-1] for j in clause) for clause in tests)
            assert (tables[d][probe] == k) == truth
            assert all(tables[d][clock.fixed[e]] >= k-1 for e in clock.base)
            if prev:
                old, us, before, was = prev
                loss, birth = i-1, clock.width+i-1
                assert old.keys()-events.keys() == {loss} and events.keys()-old.keys() == {birth}
                assert set(old.values()) == set(events.values()) == set(clock.fixed)
                spans = [d-j*m for j in range(k)]
                assert sorted([s for s, f in us if loss in f], reverse=True) == spans
                assert sorted([s for s, f in ts if birth in f], reverse=True) == spans
                assert before.keys() == tables.keys()
                for r in tables:
                    delta = {t for t in events if t != birth and tables[r][t] != before[r][t]}
                    assert bool(delta) == (r == d and truth != was)
                    assert all({before[r][t], tables[r][t]} == {k-1, k} for t in delta)
                    cases += 1
            prev = events, ts, tables, truth
    return cases


if __name__ == '__main__':
    # Last input enables the output, as in the online reduction.
    print('PASS. Strict window comparisons:',
          check(2, [[1, 2], [3]]), check(3, [[1], [2]]))
