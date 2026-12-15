"""Independent output oracles, plus the prefix bound used by the scheduler."""
from itertools import combinations, permutations, product
from random import Random

from check_delta import check, oracle, subsets
from check_net_delta import maxima
from check_time_clique import truth
from net_cap import bounded_maxima, joint_cap, temporal_cap, biclique_cap, Overflow
from net_delta import Search, joint, model
from time_clique import joint as temporal_joint, time_searches


def caps(test, expected):
    k = len(expected)
    assert test(k) == expected, (test(k), expected)
    if k:
        assert test(k-1) is None, (test(k-1), expected)
        assert test(0) is None


def audit(tasks, n):
    seen, count = set(), 0
    upper = sum(len(s.jobs[0])+(1+n*(n+2))*len(s.jobs[1]) for s in tasks)
    for phase in (0, 1):
        for s in tasks:
            for item in s.ticks(phase):
                count += 1
                if item:
                    assert item not in seen
                    seen.add(item)
                assert count <= upper*len(seen)


def compare(kind, V, old, new, a, b):
    expected = {('-', s) for s in a-b} | {('+', s) for s in b-a}
    check(joint(V, kind, old, new), expected)
    caps(lambda limit: joint_cap(V, kind, old, new, limit), expected)
    audit([Search(V, kind, '-', old, new), Search(V, kind, '+', new, old)], len(V))


def static(rng):
    # Dense orders exercise the two-chain merge beyond two-vertex rectangles.
    for n in range(2, 10):
        V = frozenset(range(n))
        for _ in range(24):
            E = {(a, b) if rng.randrange(5) else (b, a) for a, b in combinations(range(n), 2)}
            seed = frozenset(rng.sample(range(n), rng.randrange(3)))
            ok = model('ordered', E)[0]
            out = {s for s in oracle(V, ok) if seed <= s}
            assert bounded_maxima(V, seed, ok, len(out), E) == out
            if out:
                try:
                    bounded_maxima(V, seed, ok, len(out)-1, E)
                except Overflow:
                    continue
                raise AssertionError('undetected overflow')


def batches(rng):
    count = 0
    for kind in ('pairs', 'signed', 'ordered'):
        V = frozenset(range(3))
        edges = list(combinations(sorted(V), 2))
        if kind == 'signed':
            graphs = [{e: c for e, c in zip(edges, bits) if c is not None}
                      for bits in product([0, 1, None], repeat=3)]
        else:
            graphs = list(subsets(edges if kind == 'pairs' else list(permutations(V, 2))))
        cases = [(g, maxima(V, kind, g)) for g in graphs]
        for (g, a), (h, b) in product(cases, repeat=2):
            compare(kind, V, g, h, a, b)
            count += 1
        for _ in range(75):
            V = frozenset(range(6))
            def draw():
                pairs = [e for e in combinations(sorted(V), 2) if rng.randrange(6)]
                if kind == 'pairs':
                    return set(pairs)
                if kind == 'signed':
                    return {e: rng.randrange(2) for e in pairs}
                return {e if rng.randrange(3) else e[::-1] for e in pairs}
            a, b = draw(), draw()
            compare(kind, V, a, b, maxima(V, kind, a), maxima(V, kind, b))
            count += 1
    return count


def time_case(n, H, w, g, old, new, a, b):
    expected = {('-', s) for s in a-b} | {('+', s) for s in b-a}
    args = n, H, w, g, old, new
    check(temporal_joint(*args), expected)
    caps(lambda limit: temporal_cap(*args, limit), expected)
    audit(time_searches(*args)[2].values(), n)


def intervals(rng):
    count = 0
    rows = [(x, y, t) for x, y in combinations(range(3), 2) for t in range(2)]
    cases = [(s, truth(3, 2, 1, 1, s)) for s in subsets(rows)]
    for (g, a), (h, b) in product(cases, repeat=2):
        time_case(3, 2, 1, 1, g, h, a, b)
        count += 1
    for _ in range(150):
        n, H = rng.choice([3, 4, 5]), rng.randrange(3, 7)
        w = rng.randrange(1, H+1)
        g = rng.randint(1, w)
        a, b = [{(x, y, t) for x, y in combinations(range(n), 2)
                 for t in range(H) if rng.randrange(3)} for _ in range(2)]
        time_case(n, H, w, g, a, b, truth(n, H, w, g, a), truth(n, H, w, g, b))
        count += 1
    # Exponentially many window starts, only a few compressed segments.
    h = 1 << 80
    args = 2, h, 1, 1, {(0, 1, h-2)}, {(0, 1, h-2), (0, 1, h-1)}
    v = frozenset([0, 1])
    check(temporal_joint(*args), {('-', (v, h-2, h-2)), ('+', (v, h-2, h-1))})
    return count+1


def bipartite():
    left, right = frozenset(range(2)), frozenset(range(2, 5))
    cases = [(e, oracle(left | right, lambda s: set(product(s & left, s & right)) <= e))
             for e in subsets(list(product(left, right)))]
    for (p, a), (q, b) in product(cases, repeat=2):
        caps(lambda t: biclique_cap(left, right, p, q, t), a-b)
    return len(cases)**2


if __name__ == '__main__':
    rng = Random(37)
    static(rng)
    print('Graph pairs:', batches(rng), flush=True)
    print('Temporal pairs:', intervals(rng), flush=True)
    print('PASS. Biclique pairs:', bipartite())
