"""Independent truth-table checks for the binary threshold construction."""
from functools import cache
from itertools import product


def monotone(n):
    if not n:
        return (0, 1)
    prev = monotone(n - 1)
    return tuple(a | (b << (1 << (n-1))) for a in prev for b in prev if a & b == a)


def solver(n):
    full = (1 << (1 << n)) - 1
    bits = tuple(sum(1 << x for x in range(1 << n) if (x >> i) & 1)
                 for i in range(n))

    def cof(f, i):
        lo, hi = f & ~bits[i], f & bits[i]
        return lo | (lo << (1 << i)), hi | (hi >> (1 << i))

    @cache
    def depth(f):
        if f in (0, full):
            return 0
        return 1 + min(max(depth(lo), depth(hi)) for i in range(n)
                       for lo, hi in [cof(f, i)] if lo != hi)

    return bits, cof, depth


def minimum():
    # Fix the distinguished bit to be the sixth, without loss of generality.
    # Every ordered pair of comparable five-bit functions is one candidate.
    _, cof, d = solver(5)

    @cache
    def joint(l, h):
        # Ask the distinguished bit or one of the five ordinary bits.
        if l == h:
            return d(l)
        best = 1 + max(d(l), d(h))
        for i in range(5):
            l0, l1 = cof(l, i)
            h0, h1 = cof(h, i)
            if (l0, h0) != (l1, h1):
                best = min(best, 1 + max(joint(l0, h0), joint(l1, h1)))
        return best

    candidates = monotone(5)
    count = 0
    for h in candidates:
        for l in candidates:
            if l & h != l:
                continue
            count += 1
            if d(l) < d(h):
                assert joint(l, h) > d(h), (l, h)
    assert count == 7828354
    print(f'PASS. All {count:,} monotone six-bit candidates with a fixed distinguished bit.')


def terminal():
    (a, b, c, d, e, f, p), _, depth = solver(7)
    l = (a & c & e) | (b & c & e) | (a & d & e) | (b & d & e) | (a & b & f)
    l |= (a & c & f) | (b & d & f) | (c & d & f) | (a & e & f)
    h = l | (b & c & d)
    assert [depth(z) for z in (l, h, p & h, (p & h) | l)] == [5, 6, 7, 6]


def high(square, private):
    a, b, c, d = square
    i, j, p, q, r, s = private
    return (i and a and b and (j or (p and q))) or (j and c and d and (i or (r and s)))


def block(z):
    a, b, c, d = z[:4]
    return (high(z[:4], z[4:10]),
            not high(tuple(not x for x in (a, c, b, d)), tuple(not x for x in z[10:])))


def guards():
    for z in product(range(2), repeat=16):
        h, l = block(z)
        assert h <= l
        for i, bit in enumerate(z):
            if not bit:
                u, v = block(z[:i] + (1,) + z[i+1:])
                assert h <= u and l <= v
    _, _, depth = solver(6)
    avoided = set()
    for dual, swap in product(range(2), repeat=2):
        truth, rows = 0, []
        for k, r in enumerate(product(range(2), repeat=6)):
            j, i, a, b, p, q = r
            square = (1, 1, a, b) if swap else (a, b, 1, 1)
            priv = (j, i, 1, 1, p, q) if swap else (i, j, p, q, 1, 1)
            z = square + priv + (1,)*6
            if dual:
                z = tuple(not x for x in (z[0], z[2], z[1], z[3]) + z[10:] + priv)
            h, l = block(z)
            mask = j or (i and a and b and p and q)
            assert (h, l) == ((False, not mask) if dual else (mask, True))
            truth |= int((h, l)[dual]) << k
            rows.append(z)
        assert depth(truth) == 6
        avoided.update(i for i, col in enumerate(zip(*rows)) if len(set(col)) == 1)
    assert avoided == set(range(16))


def positive():
    # Test active and inactive rails, both legal choices and both invalid codes.
    for matrix in product(range(2), repeat=4):
        for (ht, lt), (hu, lu) in product(((0, 0), (0, 1), (1, 1)), repeat=2):
            for a, b, x, g, p in product(range(2), repeat=5):
                for l, h in ((0, 0), (0, 1), (1, 1)):
                    w = (a or b) and matrix[2*a+x]
                    tail = (p and h) or (w and l)
                    u = (lu or tail) if x else (hu and tail)
                    target = (lt or g) if a and b else (ht and u)
                    # Positive CNF from the clauses forbidding falsifying assignments.
                    w2 = (a or b) and all((a, b)[i] or (x, hu)[j]
                        for i, j in product(range(2), repeat=2) if not matrix[2*i+j])
                    t2 = (p and h) or (w2 and l)
                    actual = (a and b and (lt or g)) or (ht and x and lu) or (ht and (hu or x) and t2)
                    assert target == actual


if __name__ == '__main__':
    terminal()
    guards()
    positive()
    print('PASS. Terminal, 65,536 guard inputs, four restrictions and positive compilation.')
    minimum()
