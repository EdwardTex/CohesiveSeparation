"""Raw-preserving sign batches and the minimum surviving support test."""
from itertools import combinations, product

from check_caps import labels, triangle_motifs
from check_exchange import Graph, affected
from check_sign_edit import truss
from check_time_events import pair


def minima(a, lost, new):
    weak = {x for f in lost for x in f if a[x] == min(map(a.get, f))}
    return all(sum(x in f and min(map(a.get, f)) >= a[x] for f in new) >= a[x]
               for x in weak)


def incidence():
    # All pairs of 3-uniform support systems on five objects would cost
    # 4**10 iterations. Use arbitrary ranks on a small nonuniform template.
    V = range(4)
    family = [frozenset(t) for j in (2, 3) for t in combinations(V, j)]
    family = family[1:5]+family[6:]
    states = []
    for bits in product((0, 1), repeat=len(family)):
        fs = {f for f, b in zip(family, bits) if b}
        states.append((fs, labels(V, fs), {x: sum(x in f for f in fs) for x in V}))
    hits = 0
    for old, a, _ in states:
        for new, b, cap in states:
            test = minima(a, old-new, new)
            assert test == all(a[x] <= sum(x in f and min(map(a.get, f)) >= a[x]
                                            for f in new) for x in V)
            direct = all(min(map(b.get, f)) <= min(map(a.get, f)) for f in new-old)
            assert direct == all(b[x] <= a[x] for x in V)
            if all(any(max(a[x], b[x]) >= cap[x] for x in f) for f in new-old):
                hits += 1
                check = all(any(a[x] >= cap[x] for x in f) for f in new-old)
                assert (a == b) == (test and check)
    return hits


def star(k, tight):
    # Build the ring with the same physical ports. Replace the pivot fan.
    a = Graph(k, False, [])
    h = a.h
    E = set(a.base)
    a.fixed, a.data = {}, dict(a.base)
    for e in E:
        for _ in range(k-2):
            a.pad(e, k, (3, 4))
    y = h.new()
    for i in (0, 1):
        c = h.ports[1+i]
        a.pad((1, c), k, (3, 4))
        a.pin(pair(c, y), k, i)
    z = (0, y)
    a.data[z] = 0
    leaves = [h.new() for _ in range(k+int(tight))]
    for e in combinations(([y] if tight else [0, y])+leaves, 2):
        a.data[e] = 0
    if tight:
        # The pivot has only k-1 permanent supports.
        for x in leaves[:k-1]:
            a.pin((0, x), k, 0)
    changes = {z} | {(y, x) for x in leaves}
    b = {e: s ^ int(e in changes) for e, s in a.data.items()}
    old, u = truss(a.data)
    new, v = truss(b)
    assert len(u-v) == len(v-u) == 1
    assert all(sum(e in f for f in u) == sum(e in f for f in v) for e in changes)
    assert sum(z in f for f in u) == k+1-int(tight)
    assert (old[h.probe[0]], new[h.probe[0]]) == (k-1, k)
    # Every changing clique is contained in a changed triangle or its faces.
    p, q = (affected(g, z) for g in (a.data, b))
    assert len(p-q) == len(q-p) == 1
    assert all(old[e] == new[e] for e in old if e not in E | {z})


def finite(n):
    V = range(n)
    edges = list(combinations(V, 2))
    count = 0
    # Every sign pattern is gauge equivalent to one positive on a forest.
    for occupied in product((0, 1), repeat=len(edges)):
        E = [e for e, b in zip(edges, occupied) if b]
        ts = [frozenset(t) for t in triangle_motifs(E)]
        if not ts:
            continue
        comp, free = list(V), []
        for e in E:
            i, j = map(comp.__getitem__, e)
            if i == j:
                free.append(e)
            else:
                comp = [i if x == j else x for x in comp]
        masks = {e: sum(1 << i for i, f in enumerate(ts) if e in f) for e in E}
        all_t = (1 << len(ts))-1
        cache = {}
        cliques = []
        for r in range(n, 0, -1):
            for s in combinations(V, r):
                if all(e in masks for e in combinations(s, 2)):
                    cliques.append((frozenset(s), sum(1 << i for i, t in enumerate(ts)
                                                      if all(set(e) <= set(s) for e in t))))

        def get(mask):
            if mask not in cache:
                fs = {t for i, t in enumerate(ts) if mask >> i & 1}
                maximal = set()
                for s, m in cliques:
                    if not m & ~mask and not any(s <= f for f in maximal):
                        maximal.add(s)
                cache[mask] = fs, labels(E, fs), maximal
            return cache[mask]

        def toggle(mask, batch):
            for e in batch:
                mask ^= masks[e]
            return mask

        for signs in product((0, 1), repeat=len(free)):
            a = toggle(all_t, [e for e, b in zip(free, signs) if b])
            for size in range(1, len(E)+1):
                for batch in combinations(E, size):
                    b = toggle(a, batch)
                    if a == b or any((a & masks[e]).bit_count() != (b & masks[e]).bit_count()
                                     for e in batch):
                        continue
                    old, p, left = get(a)
                    new, q, right = get(b)
                    born = right-left
                    if len(born) != 1:
                        continue
                    count += 1
                    active = [e for e in batch if masks[e] & (a ^ b)]
                    idle = set(batch)-set(active)
                    height = len(next(iter(born)))-2
                    c = max(((b & masks[e]).bit_count() for e in idle), default=0)
                    assert c < size
                    for k in range(1, n-1):
                        if k <= c and (k+1 != size or any(
                                (b & masks[e]).bit_count() > k for e in active)):
                            continue
                        s = {e for e in E if p[e] >= k}
                        test = all(sum(e in f and f <= s for f in new) >= k for e in s)
                        for f in new-old:
                            assert (min(map(q.get, f)) >= k) == (height >= k)
                        test &= height < k or all(f <= s for f in new-old)
                        assert test == (s == {e for e in E if q[e] >= k})
    return count


if __name__ == '__main__':
    for k in range(2, 5):
        for tight in (False, True):
            star(k, tight)
    print('PASS. Covered batches:', incidence(), 'One-birth flips:', finite(4), finite(5))
