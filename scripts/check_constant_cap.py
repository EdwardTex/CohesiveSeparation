"""Exercise interval projections, list completion, and fixed-budget tests."""
from itertools import combinations, product
from random import Random

from check_delta import oracle, subsets
from check_net_delta import maxima
from check_time_clique import truth
from constant_cap import complete, joint_cap, temporal_cap, query
from defect_delta import Defects, tasks
from net_cap import Overflow
from net_delta import model


def check(fn, a, b):
    expected = {('-', s) for s in a-b} | {('+', s) for s in b-a}
    k = len(expected)
    assert fn(k) == expected
    if k:
        assert fn(k-1) is None
        assert fn(0) is None


def graphs():
    V = frozenset(range(4))
    cases = [(g, maxima(V, 'pairs', g)) for g in subsets(list(combinations(V, 2)))]
    count = 0
    for (p, a), (q, b) in product(cases, repeat=2):
        check(lambda k: joint_cap(V, 'pairs', p, q, k), a, b)
    for p, a in cases:
        for known in subsets(list(a)):
            k = len(a-known)
            assert complete(V, frozenset(), model('pairs', p), known, k) == a
            count += 1
            if k:
                try:
                    complete(V, frozenset(), model('pairs', p), known, k-1)
                except Overflow:
                    continue
                raise AssertionError('completion budget exceeded')
    print('Graph pairs:', len(cases)**2, 'Known lists:', count, flush=True)


def mixed(rng):
    V = frozenset(range(5))
    for _ in range(120):
        for kind in ('ordered', 'signed', 'defects'):
            def draw():
                e = [p for p in combinations(V, 2) if rng.randrange(4)]
                if kind == 'ordered':
                    return {p if rng.randrange(2) else p[::-1] for p in e}
                if kind == 'signed':
                    return {p: rng.randrange(2) for p in e}
                return Defects(V, e, 1)
            p, q = draw(), draw()
            if kind == 'defects':
                check(lambda k: query(V, tasks(p, q), k), oracle(V, p.ok), oracle(V, q.ok))
            else:
                check(lambda k: joint_cap(V, kind, p, q, k),
                      maxima(V, kind, p), maxima(V, kind, q))
        H = rng.randrange(2, 6)
        w = rng.randrange(1, H+1)
        g = rng.randrange(1, w+1)
        p, q = [{(x, y, t) for x, y in combinations(range(4), 2)
                 for t in range(H) if rng.randrange(2)} for _ in range(2)]
        check(lambda k: temporal_cap(4, H, w, g, p, q, k),
              truth(4, H, w, g, p), truth(4, H, w, g, q))


if __name__ == '__main__':
    graphs()
    mixed(Random(473))
    print('PASS. Mixed pairs: 480')
