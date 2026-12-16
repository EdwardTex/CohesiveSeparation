"""Check each guard, all off-code inputs, and the one-data-bit restriction."""
from itertools import combinations, product


def bits(n):
    while n:
        yield n & -n
        n &= n-1


def trace(x, y):
    return tuple(None if a == b else (a, b) for a, b in zip(x, y))


def criterion():
    count = 0
    for n, q in [(3, 2), (2, 3)]:
        universe = list(product(range(q), repeat=n))
        for mask in range(1 << len(universe)):
            code = [w for i, w in enumerate(universe) if mask >> i & 1]
            safe = all(z == a or z == b or any(k not in (i, j)
                       for i, j, k in zip(a, b, z))
                       for a, b in combinations(code, 2) for z in code)
            readable = {trace(a, b): b for a in code for b in code if a != b}
            ok = all(readable.get(trace(a, w), w) == w for a in code for w in universe)
            assert ok == safe
            count += 1
    print('Codebooks:', count)


class Lift:
    def __init__(self):
        words = [(a, b, a ^ b) for a, b in product(range(2), repeat=2)]
        self.code = [sum(1 << (2*i+j) for i, j in enumerate(w)) for w in words]
        self.m = 2*len(words[0])
        self.full = (1 << self.m)-1
        self.g = 4+6*self.m
        self.guard = (1 << self.g)-1
        # Two payload tests. Every other query is one of the g guards.
        self.modes = [('row', 0)] + [('tag', i) for i in range(4)]
        self.modes += [(s, i) for s in ('pair', 'reserve') for i in range(2*self.m)]
        self.width = (len(self.code)*len(self.modes)-1).bit_length()

    def pack(self, head, tag, low, high, z):
        out = (head << 4)+tag
        for col in low+high+z:
            out = (out << self.m)+col
        return out

    def word(self, u, mode, d):
        x = self.code[u]
        l, h = [self.full]*2, [0, 0]
        z = [0, 0]
        kind, i = mode
        tag = 3
        if kind == 'row':
            l = [(~x | d) & self.full]*2
            h = [~x & d]*2
        elif kind == 'tag':
            tag ^= 1 << i
            z[0] = d
        elif kind == 'pair':
            slot, j = divmod(i, self.m)
            t = 1 << j
            l[slot] ^= ~d & t
            h[slot] = d & t
            z[0] = d & ~t
        else:
            slot, j = divmod(i, self.m)
            z[slot] = 1 << j
            z[1-slot] = d
        return self.pack(u, tag, l, h, z)

    def extremes(self, d):
        return (self.pack(0, 0, [d]*2, [0]*2, [0]*2),
                self.pack(3, 15, [self.full]*2, [d]*2, [self.full]*2))

    def addresses(self):
        # None for an incomplete word, -1 for a conflict.
        out = []
        for u in range(1 << (2*self.width)):
            s = [(u >> (2*i)) & 3 for i in range(self.width)]
            if 3 in s:
                out.append(-1)
            elif 0 in s:
                out.append(None)
            else:
                out.append(sum(1 << i for i, a in enumerate(s) if a == 2))
        return out

    def run(self):
        guards = self.word(0, ('row', 0), self.code[0]) & self.guard
        all_rows = list(product(range(4), self.modes))
        all_rows += [all_rows[0]]*((1 << self.width)-len(all_rows))
        constant = (1 << 4)-1
        # A mask of possible accepting predicates on four rows. Bit u means
        # that accepting row u alone suffices, plus an unconditional bit.
        def label(d):
            if any(d >> i & 3 == 3 for i in range(0, self.m, 2)):
                return constant+1
            return (1 << self.code.index(d)) if d in self.code else 0

        answers, force = {}, [0]*4
        dep = [0]*self.m
        table = []
        for d in range(self.full+1):
            val = label(d)
            lo, hi = self.extremes(d)
            row = [self.word(u, mode, d) for u, mode in all_rows]+[lo, hi]
            table.append(row)
            for a in row:
                assert lo & ~a == a & ~hi == 0
                v = a & self.guard
                u = a >> self.g
                if v == guards:
                    assert d == self.code[u] and val == 1 << u
                else:
                    assert answers.setdefault(v, val) == val
                    if not val and (v ^ guards).bit_count() == 1:
                        force[u] |= v ^ guards
            for t in bits(d):
                for a, b in zip(row, table[d ^ t]):
                    assert b & ~a == 0
                    dep[t.bit_length()-1] |= a ^ b
        assert all(x == self.guard for x in force)
        assert all(not (a & b) for a, b in combinations(dep, 2))
        assert not (sum(dep) >> self.g)
        addr = self.addresses()
        # Check every upward edge of the auxiliary cube. Coordinates of
        # the data cube were checked once per distinct auxiliary behavior.
        index = [(-2 if x is None else x) for x in addr]
        pairs = {(index[m ^ t], j) for m, j in enumerate(index) for t in bits(m)}
        assert all(row[i] & ~row[j] == 0 for row in table for i, j in pairs)
        print('Masks:', len(addr)*len(table), 'guards:', self.g,
              'off-code observations:', len(answers))


if __name__ == '__main__':
    criterion()
    Lift().run()
    print('PASS. Frameproof criterion, exact guards, monotonicity and locality.')
