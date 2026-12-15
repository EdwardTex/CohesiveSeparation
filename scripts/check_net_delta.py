"""Endpoint oracle for mixed updates, sign changes and arc reversals."""
from itertools import combinations, product, permutations
from math import prod
from random import Random

from check_delta import oracle, subsets, check
from net_delta import joint, grouped_joint, biclique_losses, masks, anchors, model


def maxima(V, k, data):
    def ok(s):
        if k == 'pairs':
            return all(e in data for e in combinations(sorted(s), 2))
        if k == 'signed':
            return any(all(data.get((a, b)) == ((a in t) ^ (b in t))
                           for a, b in combinations(sorted(s), 2)) for t in subsets(s))
        return any(all((a, b) in data and (b, a) not in data for a, b in combinations(order, 2))
                   for order in permutations(s))
    return oracle(V, ok)


def verify(k, V, a, b, old, new):
    expected = {('-', S) for S in old-new} | {('+', S) for S in new-old}
    check(joint(V, k, a, b), expected)
    check(grouped_joint(V, k, a, b), expected)
    modified = {frozenset(e) for e in set(a) ^ set(b)}
    if k == 'signed':
        modified |= {frozenset(e) for e in a.keys() & b.keys() if a[e] != b[e]}
    for G, H, lost in ((a, b, old-new), (b, a, new-old)):
        local = list(anchors(V, model(k, G)[0], model(k, H)[0], modified))
        for T in lost:
            if model(k, H)[0](T):
                continue
            choices = list(masks(T, local))
            cover = {T-set().union(*picks) for picks in product(*choices)}
            assert maxima(T, k, H) <= cover
            assert len(cover) <= prod(map(len, choices)) <= 3**len(modified)


def batches():
    total = 0
    for k, n in [('pairs', 4), ('signed', 3), ('ordered', 3)]:
        V = frozenset(range(n))
        if k == 'signed':
            choices = combinations(sorted(V), 2)
            data = [dict(zip(combinations(sorted(V), 2), a)) for a in product([0, 1, None], repeat=len(list(choices)))]
            data = [{e: b for e, b in d.items() if b is not None} for d in data]
        else:
            rows = permutations(sorted(V), 2) if k == 'ordered' else combinations(sorted(V), 2)
            data = list(subsets(list(rows)))
        cases = [(d, maxima(V, k, d)) for d in data]
        for (a, old), (b, new) in product(cases, repeat=2):
            verify(k, V, a, b, old, new)
            total += 1
    return total


def bicliques():
    total = 0
    for n, m in [(2, 3), (3, 2), (0, 2), (2, 0)]:
        A, B = frozenset(range(n)), frozenset(range(n, n+m))
        def solutions(P):
            return oracle(A | B, lambda s: set(product(s & A, s & B)) <= P)
        cases = [(d, solutions(d)) for d in subsets(list(product(A, B)))]
        for (a, old), (b, new) in product(cases, repeat=2):
            check(biclique_losses(A, B, a, b), old-new)
            total += 1
    return total


def moon(n):
    if n < 5:
        return max(1, n)
    return 3*moon(n-3)


def flips():
    V = frozenset(range(4))
    E = list(combinations(sorted(V), 2))
    for signs in product([0, 1, None], repeat=5):
        old = {e: b for e, b in zip(E, (0, *signs)) if b is not None}
        new = dict(old)
        new[0, 1] = 1
        A, B = (maxima(V, 'signed', H) for H in (old, new))
        verify('signed', V, old, new, A, B)
        c = sum((0, i) in old and (1, i) in old for i in (2, 3))
        assert bool(A-B) == bool(B-A) == (c > 0)
        assert len(A ^ B) <= 3*moon(c)+1
    for c in range(1, 10):
        V = frozenset(range(c+2))
        new = dict.fromkeys(combinations(sorted(V), 2), 0)
        start, n = 2, c
        while n:
            p = 3 if n >= 5 else n
            for e in combinations(range(start, start+p), 2):
                del new[e]
            start, n = start+p, n-p
        old = dict(new)
        old[0, 1] = 1
        D = list(joint(V, 'signed', old, new))
        assert len(D) == len(set(D)) == 3*moon(c)+1


def sharp():
    for b in range(1, 6):
        V = frozenset(range(3*b))
        new = set(combinations(sorted(V), 2))
        old = set(new)
        for x in range(0, 3*b, 3):
            old.remove((x, x+2))
            old.add((x+2, x))
        D = list(joint(V, 'ordered', old, new))
        assert len(D) == len(set(D)) == 1+3**b
        old = new - {(x, x+1) for x in range(0, 3*b, 3)}
        D = list(joint(V, 'pairs', old, new))
        assert len(D) == len(set(D)) == 1+2**b


def random_cases():
    rng = Random(19)
    for k in ('pairs', 'ordered', 'signed'):
        for _ in range(100):
            V = frozenset(range(5))
            def sample():
                if k == 'signed':
                    return {e: rng.randrange(2) for e in combinations(sorted(V), 2) if rng.randrange(5)}
                pairs = permutations(sorted(V), 2) if k == 'ordered' else combinations(sorted(V), 2)
                return {e for e in pairs if rng.randrange(2)}
            a, b = sample(), sample()
            verify(k, V, a, b, maxima(V, k, a), maxima(V, k, b))


if __name__ == '__main__':
    print('Mixed batches:', batches(), flush=True)
    print('Biclique snapshots:', bicliques(), flush=True)
    random_cases()
    flips()
    sharp()
    print('PASS. 300 random batches, 243 flips and 19 sharp examples.')
