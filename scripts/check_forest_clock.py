"""Truth-table checks for the extra-round construction and its exact costs."""
from itertools import combinations, product


def column(n, i):
    run = 1 << i
    return ((1 << (1 << n))-1) // ((1 << run)+1) << run


def supports(n, f):
    # A pair of neighboring masks certifies that the variable is needed
    # in every restricted cube containing both masks.
    out = []
    for i in range(n):
        high = column(n, i)
        low = high >> (1 << i)
        assert not (f & low & ~(f >> (1 << i)))  # monotonicity
        out.append(low & (f ^ (f >> (1 << i))))
    return out


def gate(x, t, a, b):
    return (t & a) | (x & (t | b))


def split(n, columns):
    cases = [((1 << (1 << n))-1, 0)]
    for i in columns:
        high = column(n, i)
        cases = [(rows & (high if b else ~high), word | (b << i))
                 for rows, word in cases for b in range(2)]
    return cases


def branches():
    total = 0
    for n in [1, 2]:
        for k in range(n+1):
            M = 4*n
            L = M+k+1
            data = [column(L, i) for i in range(n)]
            for x, y in product(range(1 << n), repeat=2):
                agree = [i for i in range(n) if not (x ^ y) >> i & 1]
                extra = iter(column(L, i) for i in range(n, L))
                f = 0
                for i in set(range(n))-set(agree):
                    f |= gate(data[i], next(extra), next(extra), next(extra))
                for t in extra:
                    f |= t
                for b in (1, 0):
                    for i in agree:
                        if x >> i & 1 == b:
                            f = f & data[i] if b else f | data[i]
                edge = supports(L, f)
                for a in range(k+1):
                    for S in combinations(range(n), a):
                        mask = sum(1 << i for i in S)
                        for rows, w in split(L, S):
                            count = sum(bool(z & rows) for i, z in enumerate(edge) if i not in S)
                            unresolved = (x & mask) == (y & mask) == w
                            if unresolved:
                                assert count == L-a and 0 < f & rows < rows
                            elif a == k:
                                assert count <= M
                            total += 1
    print('Residual support and both possible labels:', total, 'cases')


def two_rounds(n, f, budget):
    edges = supports(n, f)
    for k in range(budget+1):
        for S in combinations(range(n), k):
            if all(sum(bool(e & rows) for i, e in enumerate(edges) if i not in S)
                   <= budget-k for rows, _ in split(n, S)):
                return True
    return False


def tiny():
    # Single dual-rail address, one guard and one test, no replication.
    # Enumerate *all* first batches, including guesses of private bits.
    for k, reject in product(range(2), repeat=2):
        n = 2+4+(5+k)
        g, p, *bits = [column(n, i) for i in range(n)]
        guard = bits[0] | bits[1] | bits[2] | bits[3]
        x, t, a, b, *fill = bits[4:]
        pair = gate(x, t, a, b)
        for q in fill:
            pair |= q
        if not reject:
            pair = (1 << (1 << n))-1
        f = (g & p) | (g & guard) | (p & pair)
        assert two_rounds(n, f, 2+4+k) == bool(k or not reject)
    print('Two rounds: all four one-column decisions')


def pointers():
    # Two steps with two cells per pointer. Verify the first-invalid
    # convention against every assignment, also on inactive cells.
    n = 8
    f = 0
    for m in range(1 << n):
        def read(j):
            return m >> (2*j) & 3
        a = read(0)
        if a not in (1, 2):
            accept = a == 3
        else:
            b = read(a)
            accept = b == 3 or b in (1, 2) and bool(m >> (5+b) & 1)
        f |= int(accept) << m
    assert all(supports(n, f))
    print('Pointer monotonicity:', 1 << n, 'masks')


if __name__ == '__main__':
    branches()
    tiny()
    pointers()
    print('PASS. Challenge and address tests.')
