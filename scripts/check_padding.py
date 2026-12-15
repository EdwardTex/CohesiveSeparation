"""Small explicit padded hypergraphs over GF(8), with a powerset oracle."""
from itertools import product


def mul(x, y):
    # t^3 + t + 1
    z = 0
    while y:
        if y & 1:
            z ^= x
        x <<= 1
        if x & 8:
            x ^= 11
        y >>= 1
    return z


def minimal(edges):
    def hits(t):
        return all(t & e for e in edges)
    return {t for t in range(1 << 10) if hits(t) and all(
        not hits(t ^ (1 << i)) for i in range(10) if t & (1 << i))}


def check(clauses):
    base = [3 << (2*i) for i in range(5)] + clauses
    padded = set()
    for j, e in enumerate(base):
        # Within block i the two lines are 0 and t+i. The latter collides
        # with 0 at precisely one evaluation point.
        choices = []
        for i in range(5):
            choices.append({sum(1 << (2*i+b) for b in (0, 1)
                                if (mul(b, j) ^ mul(b, i)) != tag)
                            for tag in range(8)})
        padded.update(e | sum(a) for a in product(*choices))
    large = {sum(1 << (2*i+b) for i, b in enumerate(bits))
             for bits in product((0, 1), repeat=5)}
    large = {s for s in large if all(s & c for c in clauses)}
    tr = minimal(padded)
    small = {s for s in tr if s.bit_count() <= 4}
    assert tr - small == large
    assert bool(minimal(small) - padded) == bool(large)


if __name__ == '__main__':
    for x, y in product((0, 1, 2, 3, 5, 21, 42, 341, 682), repeat=2):
        check([x, y])
    print('PASS. 81 padded hypergraphs, including empty clauses and contradictory units.')
