"""Reconstruct simplex layers independently of the two online algorithms."""

from collections import Counter
from itertools import combinations, product
from random import Random

from heapq import heapify, heappop, heappush

from check_facet_rows import joint
from ridge_index import MixedIndex, PreloadIndex, RidgeIndex, lift


def sets(a, r):
    return map(frozenset, combinations(a, r))


def profile(faces, r, s):
    members = [set(sets(w, r)) for w in faces[s]]
    incidence = {x: set() for x in faces[r]}
    for i, family in enumerate(members):
        for x in family:
            incidence[x].add(i)
    heap = [(len(idx), x) for x, idx in incidence.items()]
    heapify(heap)
    value, out = 0, {}
    while heap:
        d, x = heappop(heap)
        if x in out:
            continue
        value = max(value, d)
        out[x] = value
        for i in incidence[x]:
            for y in members[i]-{x}:
                incidence[y].remove(i)
                heappush(heap, (len(incidence[y]), y))
    return out


def snapshot(vertices, edges, p):
    faces = {r: {s for e in edges for s in sets(e, r)} for r in range(1, p)}
    faces[p] = edges
    # Count cofacets by intersecting the incidence lists in the static graph.
    # Only active subfaces can have positive support.
    top = set()
    adj = {v: set() for v in vertices}
    for e in edges:
        for v in e:
            adj[v].update(e)
    for e in edges:
        for v in set.intersection(*(adj[w] for w in e))-e:
            if all(t in edges for t in sets(e | {v}, p)):
                top.add(e | {v})
    for f in top:
        for v in set.intersection(*(adj[w] for w in f))-f:
            assert any(t not in top for t in sets(f | {v}, p+1))
    faces[p+1] = top
    faces[p+2] = set()
    facets = (edges - {e for f in top for e in sets(f, p)}) | top
    scalar = {(r, s): profile(faces, r, s) for r in range(1, p+1)
              for s in range(max(p, r+1), p+2)}
    combined = {}
    for r in range(1, p):
        for k in (1, p+2):
            for op in (min, max):
                combined[r, k, op] = joint(
                    faces, p, r, lambda c: op(c[p], c[p+1]) >= k)
    return faces, facets, scalar, combined


def protected(matrix, p, selected, width=1):
    vertices, edges, writes, probes, aux, rows = lift(matrix, p, width)
    keys = sum(writes+probes, [])
    size = len(vertices)+len(edges)+len(keys)
    idx = RidgeIndex(p, edges, size)
    tab = PreloadIndex(edges, keys, vertices)
    mixed = MixedIndex(edges, keys, vertices)
    faces, old, levels, tests = snapshot(vertices, edges, p)
    initial = old
    events = []
    for c in range(len(writes)-1):
        # Earlier contexts are negative. Keep writes and negative probes.
        events.append((writes[c][0], {aux[0]}))
        events.extend((e, set()) for j, e in enumerate(probes[c]) if not matrix[0][j])
    events += [(writes[-1][i], {aux[i]}) for i in selected]
    for j, e in enumerate(probes[-1]):
        hit = {rows[i] for i in selected if matrix[i][j]}
        assert len(hit) <= 1
        events.append((e, hit))
    for f, want in events:
        assert idx.insert(f) == tab.insert(f) == mixed.insert(f) == want
        edges = edges | {f}
        after, new, labels, combined = snapshot(vertices, edges, p)
        assert all(faces[r] == after[r] for r in range(1, p))
        assert old <= new and new-old == {f | want}
        assert tab.seen == set().union(*(new-initial))
        assert all(levels[j].items() <= labels[j].items() for j in levels)
        assert labels[p, p+1][f] == len(want)
        assert tests == combined
        old, faces, levels = new, after, labels
    for i, w in enumerate(rows):
        assert sum(w in c for c in old-initial) == (1+sum(matrix[i]) if i in selected else 0) + (len(writes)-1 if i==0 else 0)
    return len(events), len(edges)


def all_hosts():
    count = volume = 0
    for p in (2, 3, 4, 5):
        for a, b in product((0, 1), repeat=2):
            matrix = [[a, b], [1-a, 1-b]]
            for selected in ([0], [0, 1]):
                m, n = protected(matrix, p, selected)
                count += m
                volume = max(volume, n)
    for p in (2, 3, 4):
        m, n = protected([[1,0],[0,1]], p, [0,1], 2)
        count += m
        volume = max(volume, n)
    return count, volume


def random_histories():
    rng = Random(98)
    checked = 0
    for p in range(2, 6):
        domain = set(range(p+4))
        complete = list(sets(domain, p))
        for _ in range(8):
            rng.shuffle(complete)
            a = rng.randrange(len(complete)//2)
            active = set(complete[:a])
            targets = complete[a:]
            idx = RidgeIndex(p, active, len(domain)+len(complete))
            direct = PreloadIndex(active, targets, domain)
            mixed = MixedIndex(active, targets, domain)
            for f in targets:
                active.add(f)
                expected = {w for w in domain-f
                            if all(q in active for q in sets(f | {w}, p))}
                assert idx.insert(f) == direct.insert(f) == mixed.insert(f) == expected
                checked += 1
            assert mixed.work**p <= p**p * len(targets)**2 * (p*len(active))**(p-1)*p
    return checked


def stress():
    promotions = checked = 0
    for p in range(2, 7):
        e = frozenset(range(p))
        outside = set(range(p, 14*p))
        targets = [(e-{i}) | {v} for v in outside for i in e]
        base = {f for f in targets if 0 not in f}
        idx = RidgeIndex(p, base, len(targets)+14*p+1)
        current = set(base)
        for f in targets:
            if f in base:
                continue
            idx.insert(f)
            current.add(f)
            assert idx.link(e) == {w for w in outside
                                   if set(sets(e | {w}, p)) - {e} <= current}
            checked += 1
        assert e in idx.cache and idx.insert(e) == outside
        assert idx.promotions >= p-1
        promotions += idx.promotions
    return checked, promotions


def batches():
    # Exhaust tiny block calls. For testing only, use every singleton
    # sample as well as the full sample. Force invalid calls to fail
    # silently or abort. No probabilistic statement depends on this loop.
    calls = discarded = full = bad = 0
    for bits in product((0, 1), repeat=4):
        matrix = [bits[:2], bits[2:]]
        for abort in (False, True):
            used = 0
            for left, right in product(product((0, 1), repeat=2), repeat=2):
                truth = [i for i in range(2) if left[i] and
                         any(matrix[i][j] and right[j] for j in range(2))]
                signals = []
                for sample in ((0,1), (0,), (1,)):
                    hit = [sum(left[i]*matrix[i][j] for i in sample)
                           for j in range(2) if right[j]]
                    invalid = any(k > 1 for k in hit)
                    signals.append(abort if invalid else any(hit))
                    bad += int(invalid)
                calls += 1
                used += 1
                assert any(signals) == bool(truth)
                if any(signals):
                    discarded += 1
                    used = 0
                elif used == 3:
                    full += 1
                    used = 0
    assert full*3 + discarded <= calls
    return calls, bad, full, discarded


if __name__ == '__main__':
    print('Block calls, invalid trials, full and discarded batches', batches(), flush=True)
    print('General link steps', random_histories(), flush=True)
    print('Heavy target checks and promotions', stress(), flush=True)
    print('Frozen steps and largest record count', all_hosts(), flush=True)
    print('PASS. Ridge links, local counts, frozen scalar labels and joint tests.')
