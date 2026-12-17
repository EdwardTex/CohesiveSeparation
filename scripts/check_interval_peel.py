"""Compare interval peeling with literal fixed points on small systems."""
from itertools import combinations, product
from random import Random

from interval_peel import decompose, temporal


def oracle(objects, score):
    live = set(objects)
    out = {}
    k = 0
    while live:
        bad = {x for x in live if score(x, live) <= k}
        if not bad:
            k += 1
        for x in bad:
            out[x] = k
        live -= bad
    return out


def rules_trial(rng):
    n = rng.randrange(1, 10)
    owners = list(range(n)) + [rng.randrange(n) for _ in range(rng.randrange(15))]
    rng.shuffle(owners)
    rules = []
    for _ in range(rng.randrange(48)):
        lo, hi = sorted(rng.sample(range(len(owners)+1), 2))
        rules.append((set(rng.sample(range(n), rng.randrange(n+1))), rng.randrange(6), lo, hi))

    def score(x, live):
        return min(len({k for req, k, a, b in rules if a <= j < b and req <= live})
                   for j, owner in enumerate(owners) if owner == x)

    assert decompose(owners, rules) == oracle(owners, score)


def event_trial(events, d):
    for truss, distinct in product((False, True), repeat=2):
        def score(i, live):
            t, a, b = events[i]
            if not truss:
                return min(len({(u+v-x if distinct else j) for j in live
                                for s, u, v in [events[j]] if x in (u, v) and abs(t-s) <= d})
                           for x in (a, b))
            keys = set()
            for j, h in combinations(live-{i}, 2):
                u, p, q = events[j]
                v, r, s = events[h]
                nodes = {a, b, p, q, r, s}
                if len(nodes) == 3 and len({frozenset(e) for e in ((a, b), (p, q), (r, s))}) == 3:
                    if max(t, u, v)-min(t, u, v) <= d:
                        keys.add(next(iter(nodes-{a, b})) if distinct else (j, h))
            return len(keys)

        assert temporal(events, d, truss, distinct) == oracle(range(len(events)), score)


if __name__ == '__main__':
    rng = Random(27)
    for _ in range(1500):
        rules_trial(rng)
    for _ in range(300):
        events = [(rng.randrange(5), *rng.sample(range(4), 2)) for _ in range(rng.randrange(14))]
        event_trial(events, rng.randrange(6))
    m = 120
    repeated = [(t, a, b) for t in range(m) for a, b in combinations(range(3), 2)]
    for truss, distinct, level in ((False, False, 2*m), (False, True, 2),
                                   (True, False, m*m), (True, True, 1)):
        assert set(temporal(repeated, m, truss, distinct).values()) == {level}
    print('PASS. 1500 interval systems, 1200 temporal fixed points, four dense repeated-pair tests')
