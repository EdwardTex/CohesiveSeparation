"""Compare rank certificates with independent round-limited search on four bits."""
from functools import cache
from itertools import combinations
from check_cube_depth import monotone


@cache
def batches(rows, k):
    available = [i for i in range(4) if len({(r >> i) & 1 for r in rows}) == 2]
    result = []
    for cost in range(1, min(k, len(available)) + 1):
        for block in combinations(available, cost):
            mask = sum(1 << i for i in block)
            groups = {}
            for r in rows:
                groups.setdefault(r & mask, []).append(r)
            result.append((cost, tuple(map(tuple, groups.values()))))
    return result


@cache
def feasible(f, rows, k, rounds):
    if len({(f >> r) & 1 for r in rows}) == 1:
        return True
    return rounds > 0 and any(all(feasible(f, group, k-cost, rounds-1)
                                  for group in groups)
                              for cost, groups in batches(rows, k))


@cache
def covered(f, rows, k, rounds):
    # Maximize the positive count of a tree lying below f.
    # At a leaf it suffices to inspect the least point of the subcube.
    if not rounds or not k:
        return len(rows) if (f >> min(rows)) & 1 else 0
    return max([covered(f, rows, 0, 0)] + [
        sum(covered(f, group, k-cost, rounds-1) for group in groups)
        for cost, groups in batches(rows, k)])


def check_projection():
    # Compare singleton / co-singleton classification with every truth-table entry.
    bits = [sum(1 << x for x in range(16) if (x >> i) & 1) for i in range(4)]
    for f in monotone(4):
        for i, column in enumerate(bits):
            on = 1 << i
            test = ((f >> on) & 1) and not ((f >> (15-on)) & 1)
            assert bool(test) == (f == column)
        assert ((f & 1) == (f >> 15)) == (f in (0, 65535))


def check():
    rows = tuple(range(16))
    cases = 0
    for f in monotone(4):
        if f & 1:
            continue
        for k in range(5):
            for rounds in range(1, 5):
                c = covered(f, rows, k, rounds)
                m, rem = divmod((1 << k)*c, len(rows))
                assert not rem
                score = 2*m + int(c < f.bit_count())
                assert int(bool(f)) <= score < 2 << k
                assert feasible(f, rows, k, rounds) == (score % 2 == 0)
                cases += 1
    for k in range(4):
        for positives in range(2 << k):
            f = sum(1 << i for i in rows if i >> (3-k) >= (2 << k)-positives)
            for rounds in range(1, 5):
                assert feasible(f, rows, k, rounds) == (positives % 2 == 0)
    print(f'PASS. {cases} rank comparisons and all four-bit threshold reductions.')


if __name__ == '__main__':
    check_projection()
    check()
