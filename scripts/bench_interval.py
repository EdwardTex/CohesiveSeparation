"""Compare two exact decompositions on one repeated triangle. Timings vary."""
import gc
from itertools import combinations, product
from statistics import median
from time import perf_counter

from interval_peel import temporal
from check_caps import labels


def explicit(events, radius):
    # Pair identities are interleaved by timestamp. Generate closed triples directly.
    assert radius >= len(events)//3-1
    groups = [range(i, len(events), 3) for i in range(3)]
    triangles = [frozenset(t) for t in product(*groups)]
    return labels(range(len(events)), triangles)


def trial(function, s):
    events = [(i, x, y) for i in range(s) for x, y in combinations(range(3), 2)]
    times = []
    for _ in range(3):
        gc.collect()
        start = perf_counter()
        values = function(events, s)
        times.append(perf_counter()-start)
        assert values == dict.fromkeys(range(3*s), s*s)
    return round(1000*median(times), 2)


if __name__ == '__main__':
    print('s,triples,rules,expanded_ms,interval_ms')
    for s in (8, 16, 32, 64, 96):
        print(s, s**3, 3*s*s, trial(explicit, s),
              trial(lambda e,d: temporal(e, d, truss=True), s), sep=',', flush=True)
