"""Independent differential checks of history masks and the two online cuts."""

from collections import Counter
from itertools import combinations, product
from random import Random

from check_bipartite import core, delta
from check_caps import labels, butterflies
from sparse_stream import SignIndex, ThreeIndex, MaskIndex, closures
from sparse_hosts import matrix_host, row_host


def subsets(a):
    return (frozenset(t) for k in range(len(a)+1) for t in combinations(a,k))


def closed(edges, rows, cols):
    out = set()
    for a in subsets(rows):
        b = frozenset(j for j in cols if all((i,j) in edges for i in a))
        if all(any((i,j) not in edges for j in b) for i in rows-a):
            out.add((a,b))
    return out


def small():
    rows,cols = set(range(2)),set(range(3))
    cells = set(product(rows,cols))
    stats = Counter()
    def dfs(g,old,initial,history,ice):
        for e in cells-g:
            h = g | {e}
            new = closed(h,rows,cols)
            if not old <= new:
                continue
            born = new-old
            assert set(closures(g,*e)) == born
            seq = history+[e]
            frozen = ice and all(core(g,a,b)==core(h,a,b)
                                 for a,b in product(range(2,4),range(2,3)))
            if frozen:
                assert len(born)<=3
                assert all(max(Counter(s).values())<=2 for s in zip(*seq))
                stats['frozen'] += 1
            stats['lossless'] += 1
            for threshold in (0,1,5):
                streams = [MaskIndex(initial,rows,cols,threshold,3,6)]
                if frozen:
                    streams.append(ThreeIndex(initial,threshold))
                for ds in streams:
                    for step in seq:
                        ds.insert(*step)
                    for d,shore in enumerate((rows,cols)):
                        for v in shore:
                            assert ds.delta(d,v) == sum(v in pair[d] for pair in new
                                                         if pair not in closed(initial,rows,cols))
            dfs(h,new,initial,seq,frozen)
    for g in subsets(cells):
        dfs(g,closed(g,rows,cols),g,[],True)
    return dict(stats)


def four():
    rows = cols = set(range(4))
    initial = set(product([0,3],[1,2])) | set(product([1,2],[0,3])) | {(2,2)}
    for t in (0,1,2):
        ds = MaskIndex(initial,rows,cols,t,1,4)
        g = initial
        preload = old = closed(g,rows,cols)
        for e,want in [((1,1),2),((0,0),4)]:
            ds.insert(*e)
            g = g | {e}
            new = closed(g,rows,cols)
            assert old <= new and len(new-old)==want
            for d,v in product(range(2),rows):
                assert ds.delta(d,v)==sum(v in c[d] for c in new-preload)
            old = new


def one_birth():
    r, s = 2, 3
    cases = 0
    for bits in product((0, 1), repeat=r*s):
        data = [bits[i*s:(i+1)*s] for i in range(r)]
        rows, cols, base, writes = row_host(data)
        initial = closed(base, rows, cols)
        levels = labels(base, butterflies(base))
        caps = list(product(range(2, len(cols)+1), range(2, len(rows)+1)))
        old = {k: core(base, *k) for k in caps}
        size = len(rows) + len(cols) + len(base) + r
        for selected in subsets(range(r)):
            g, family = base, initial
            indexes = [SignIndex(g, size, t) for t in (1, size//3, size)]
            exact = ThreeIndex(g, 1)
            for i in sorted(selected):
                g = g | {writes[i]}
                for ds in indexes + [exact]:
                    ds.insert(*writes[i])
                new = closed(g, rows, cols)
                assert family < new and len(new-family) == 1
                family = new
            assert levels.items() <= labels(g, butterflies(g)).items()
            assert all(core(g, *k) == old[k] for k in caps)
            for d, shore in enumerate((rows, cols)):
                for point in shore:
                    gain = sum(point in pair[d] for pair in family-initial)
                    assert exact.delta(d, point) == gain
                    assert all(ds.positive(d, point) == (gain > 0) for ds in indexes)
                    if d == 1 and point < s:
                        assert gain == sum(data[i][point] for i in selected)
            cases += 1
    return cases


def hosts():
    rng = Random(488)
    cases = checks = 0
    for n in (1,2,3,5):
        for encoded in (False,True):
            for index in range(5):
                data = [[rng.randrange(2) for _ in range(n)] for _ in range(n)]
                if index==0:
                    data = [[1]*n for _ in range(n)]
                g,d,writes,reads,z = matrix_host(data,encoded)
                # One witnessing row may hit several probes.
                selected = {rng.randrange(n)}
                selected.update(i for i in range(n) if not any(data[i]))
                if index==1:
                    selected.clear()
                events = [writes[i] for i in selected]+reads
                total = hits = 0
                direct = index==0 and n<=2
                if direct:
                    levels = labels(g,butterflies(g))
                    caps = [(a,b) for a,b in product(range(2,d+2),repeat=2)]
                    before = {k:core(g,*k) for k in caps}
                if not encoded:
                    observers = [ThreeIndex(g,k) for k in (1,n+2)]
                    expected = Counter()
                for time,e in enumerate(events,1):
                    j = time-1-len(selected)
                    hit = sum(data[i][j] for i in selected) if j>=0 else 0
                    expected_b = 3 if j<0 else 2+encoded+hit
                    changes = closures(g,*e)
                    assert len(changes)==expected_b and delta(g|{e},e)==(expected_b,0)
                    x,y = e
                    old_left,old_right = map(set,zip(*g))
                    for a,b in changes:
                        for u,v in ((a-{x},b),(a,b-{y})):
                            assert any(all((r,c) in g for c in v) for r in old_left-u) or any(
                                all((r,c) in g for r in u) for c in old_right-v)
                    if encoded:
                        total += sum(z in c for _,c in changes)
                        hits += hit
                        assert total == 2*time+hits
                    else:
                        for pair in changes:
                            for side,shore in enumerate(pair):
                                expected.update((side,v) for v in shore)
                        for ds in observers:
                            ds.insert(*e)
                            assert ds.endpoint(time) == expected_b
                            assert all(ds.delta(side,v)==amount
                                       for (side,v),amount in expected.items())
                    g.add(e)
                    if direct:
                        after = labels(g,butterflies(g))
                        assert levels.items() <= after.items()
                        levels = after
                        assert all(core(g,*k) == before[k] for k in caps)
                        checks += 1
                    cases += 1
    return cases,checks


def packing():
    # Test the earliest-edit bound on all prefixes of random complete histories.
    rng = Random(12)
    cases = 0
    for p in (2,3,4):
        for _ in range(40):
            domain = set(range(8))
            missing = rng.sample(list(map(frozenset,combinations(domain,p))),6)
            deg = max(Counter(v for e in missing for v in e).values())
            k = 0
            for i,e in enumerate(missing):
                feasible = [a for a in subsets(domain)
                            if not any(f<=a for f in missing[i+1:])]
                born = [a for a in feasible if e<=a and not any(a<b for b in feasible)]
                k = max(k,len(born))
                for a in feasible:
                    size = sum(f<=a for f in missing[:i+1])
                    c = 1
                    while p**c <= k:
                        c += 1
                    assert size <= (p*deg)**2*c
                cases += 1
    return cases


if __name__ == '__main__':
    four()
    print('Small histories',small(),flush=True)
    print('One-birth matrix/selection cases',one_birth(),flush=True)
    print('Matrix steps, direct peel comparisons',hosts(),flush=True)
    print('Uniform steps',packing())
    print('PASS. Online gains, guarded hosts and sparse edit histories.')
