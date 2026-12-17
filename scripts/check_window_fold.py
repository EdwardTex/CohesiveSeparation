"""Physical-time tests. Every comparison uses t//rate, including ties."""
from bisect import bisect_left, bisect_right
from collections import defaultdict
from copy import copy
from heapq import heapify, heappop, heappush
from itertools import product

from check_caps import labels, triangle_motifs
from check_slide import triples
from window_fold import Window, layout


def cores(events, rate, d):
    # Peel by the smaller of the two local incidence counts.
    star = defaultdict(list)
    for t in sorted(events):
        for x in events[t]:
            star[x].append(t)

    def interval(t, x):
        z = t//rate
        return bisect_left(star[x], (z-d)*rate), bisect_right(star[x], (z+d+1)*rate-1)

    support = {}
    for t, e in events.items():
        for x in e:
            lo, hi = interval(t, x)
            support[t, x] = hi-lo
    heap = [(min(support[t, x] for x in e), t) for t, e in events.items()]
    heapify(heap)
    level, out = 0, {}
    while heap:
        k, t = heappop(heap)
        if t in out:
            continue
        level = max(level, k)
        out[t] = level
        for x in events[t]:
            lo, hi = interval(t, x)
            for u in star[x][lo:hi]:
                if u != t and u not in out:
                    support[u, x] -= 1
                    heappush(heap, (support[u, x], u))
    return out


def output(matrix, bits, n):
    return bits[-1] and any(bits[i] and bits[n+j] for i, j in matrix)


def check_core(n, matrix, k, rate, q=1):
    host = Window('core', k, n, matrix, q, rate)
    d, r = host.D, host.rate
    cases = {}
    assert not list(triangle_motifs(host.fixed.values()))
    # Compute from the actual event sets, before / at / after the target.
    for bits in product((0, 1), repeat=2*n+1):
        for step, frame in enumerate(host.frames(bits)):
            prefix = bits[:step*r]
            if prefix in cases:
                continue
            assert set(frame.values()) == set(host.fixed.values()) | set(host.old)
            hit = len(prefix) == len(bits) and output(matrix, bits, n)
            prev = cases.get(bits[:(step-1)*r]) if step else None
            tables = {}
            for radius in (0, 96*host.B, d-1, d, d+1, host.width):
                table = tables[radius] = cores(frame, r, radius)
                if radius == d:
                    assert (table[host.probe] >= k) == bool(hit)
                if prev:
                    old = prev[radius]
                    diff = {t for t in old.keys() & table.keys() if old[t] != table[t]}
                    assert bool(diff) == bool(hit and radius == d)
                    assert all((old[t], table[t]) == (k-1, k) for t in diff)
            cases[prefix] = tables
    return len(cases)-1


def check_truss(n, matrix, k, rate, q=1):
    h = Window('truss', k, n, matrix, q, rate)
    # Verify from the full pair graph that no shield contributes a triangle.
    assert all(not (f & h.shields) for f in triangle_motifs(h.at))
    # Shields are stationary and contribute no triples. Omit them before
    # copying prefixes. Keep just the current branch of the binary tree.
    h = copy(h)
    h.fixed = {t: e for t, e in h.fixed.items() if e not in h.shields}
    d, r = h.D, h.rate
    cache = {}
    total = 0
    for bits in product((0, 1), repeat=2*n+1):
        for step, frame in enumerate(h.frames(bits)):
            prefix = bits[:step*r]
            if prefix in cache:
                continue
            assert set(frame.values()) == set(h.fixed.values()) | set(h.old)
            hit = len(prefix) == len(bits) and output(matrix, bits, n)
            for old_prefix in list(cache):
                if old_prefix != prefix[:len(old_prefix)]:
                    del cache[old_prefix]
            total += 1
            base = frame
            motifs = [(max(f)//r-min(f)//r, f) for _, f in triples(base)]
            radii = {s for s, _ in motifs if s >= d-(k-1)*h.length} | {d-1, d, d+1, 0}
            tables = {z: labels(base, (f for s, f in motifs if s <= z)) for z in radii}
            assert (tables[d][h.probe] >= k) == bool(hit)
            if step:
                last, previous = cache[bits[:(step-1)*r]]
                assert previous.keys() == tables.keys()
                for i in range((step-1)*r, min(step*r, len(bits))):
                    spans = sorted((d-j*h.length for j in range(k)))
                    assert sorted(s for s, f in last if i in f) == spans
                    assert sorted(s for s, f in motifs if h.width*r+i in f) == spans
                for z, table in tables.items():
                    old = previous[z]
                    diff = {t for t in old.keys() & table.keys() if old[t] != table[t]}
                    assert bool(diff) == bool(hit and z == d)
                    assert all((old[t], table[t]) == (k-1, k) for t in diff)
            cache[prefix] = motifs, tables
    return total-1


def check_shields():
    h = Window('truss', 2, 1, {(0, 0)}, 1, 2)
    for d in (0, 20*h.B-1, 20*h.B, h.D, h.width):
        for bits in ((0, 1, 1), (1, 1, 1)):
            prev = {}
            for frame in h.frames(bits):
                table = cores(frame, h.rate, d)
                assert all(prev[t] == table[t] for t in prev.keys() & frame.keys())
                prev = table


def check_layout():
    for n in range(1, 17):
        matrix = set(product(range(n), repeat=2))
        for q in range(1, n+1):
            layout(n, matrix, q)



def depth_cases():
    # The sixth layer shares physical time with the early guard wings.
    # Exercise that overlap and a grouped layout on the same query.
    from interval_peel import temporal
    n = 7
    matrix = {(0, n-1)}
    for q in (1, 3):
        for family, k in (('core', 2), ('core', 3), ('truss', 2)):
            h = Window(family, k, n, matrix, q=q, rate=4, slack=5)
            if family == 'truss':
                assert all(not (f & h.shields) for f in triangle_motifs(h.at))
                h.fixed = {t: e for t, e in h.fixed.items() if e not in h.shields}
            for value in (0, 1):
                bits = [1]+[0]*(2*n-2)+[value, 1]
                frame = list(h.frames(bits))[-1]
                if family == 'core':
                    events = [(t//h.rate, *frame[t]) for t in frame]
                    by_id = temporal(events, h.D)
                    table = {t: by_id[i] for i, t in enumerate(frame)}
                    assert table == cores(frame, h.rate, h.D)
                else:
                    active = (f for _, f in triples(frame)
                              if max(f)//h.rate-min(f)//h.rate <= h.D)
                    table = labels(frame, active)
                assert (table[h.probe] >= k) == bool(value)
    print('PASS. Long routes, grouped tiers, physical lane ties, and interval Core cross-checks')



if __name__ == '__main__':
    depth_cases()
    check_layout()
    print('PASS. 136 dense layouts')
    for k in (2, 3, 4):
        print('Core', k, check_core(1, {(0, 0)}, k, 1),
              check_core(2, {(0, 1), (1, 0)}, k, 2))
    for k in (2, 3):
        print('Truss', k, check_truss(1, {(0, 0)}, k, 1),
              check_truss(2, {(0, 1), (1, 0)}, k, 2))
    # A full vector pair in one tick, with an unoccupied lane.
    for k in (2, 3):
        assert check_core(1, set(), k, 4) == 8
    assert check_truss(1, set(), 2, 4) == 8
    check_shields()
    print('PASS. Moving pairs, aggregate graph, guards and tie-preserving event peeling')
