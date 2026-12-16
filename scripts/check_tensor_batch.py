"""Brute-force streams, Cartesian rows and exact signed contractions."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import log2
from random import Random

from check_facet_rows import all_faces, maximal
from couple_index import clean
from fork_index import subsets
from tensor_batch import Batch, boxes, contraction, dictionary


def streams(rng):
    counts = Counter()
    for p in range(3, 6):
        domain = set(range(2*p))
        for trial in range({3: 26, 4: 10, 5: 3}[p]):
            alphabet = list(subsets(domain, p))
            rng.shuffle(alphabet)
            seq = alphabet[:rng.randrange(3, 8)]
            if trial == 0:
                seq = [alphabet[0], next(f for f in alphabet if f & alphabet[0]
                       and f != alphabet[0]), frozenset(domain-alphabet[0])]
                # Remove the mixed edit from the union to force a published hit.
                domain2 = domain | {2*p}
                seq[1] = frozenset([2*p, *range(p-1)])
                alphabet = list(subsets(domain2, p))
            else:
                domain2 = domain
            base = set(alphabet)-set(seq)
            cur = set(base)
            expected = []
            for e in seq:
                cur.add(e)
                expected.append({c for c in maximal(all_faces(domain2, cur, p)) if e <= c})
            load = Counter(r for f in seq for r in subsets(f, p-1))
            for width in [1, 2, 3, max(len(base)//2, 4)]:
                ds = Batch(domain2, base, p, max(map(len, expected)),
                           max(load.values()), width, len(seq))
                for i, (f, target) in enumerate(zip(seq, expected)):
                    found, mask = ds.step(f)
                    assert target == found
                    assert mask == ds.listed_edits(f, target)
                    assert len(ds.pending)+len(ds.filling) < 2*width
                    if width == 1:
                        # Test every record as a future query via sorted
                        # versions, including doubles of a colour.
                        cells = Counter(key for box in boxes(domain2, f, found, mask)
                                        for key in product(*box))
                        for e in alphabet:
                            hits = cells[tuple(sorted(e))]
                            assert hits == (not e & f and clean(base, p, e, f))
                            counts['row checks'] += 1
                    done = max(0, (i+1)//width-1)*width
                    for e in seq[i+1:]:
                        if e <= ds.heavy:
                            before = {g for g in seq[:done] if not e & g and clean(base, p, e, g)}
                            assert before == ds.table[ds.visible[tuple(sorted(e))]]
                counts.update(ds.hits)
    assert all(counts[k] for k in ['repair', 'published hits', 'heavy', 'light'])
    return counts


def arithmetic(rng):
    weights, table = dictionary(range(12), 4)
    for i in range(5):
        for s in subsets(range(12), i):
            assert table[sum(weights[f] for f in s)] == s
    slopes = [0, 1, 3, 4]
    assert all(d == e for d, e, f in product(slopes, repeat=3) if d+e == 2*f)
    codes = list(product(range(4), slopes))
    for n in range(1, 5):
        for _ in range(8):
            rng.shuffle(codes)
            rows = [[[rng.randrange(-3, 4) for _ in range(n)] for _ in range(3)]
                    for _ in range(n*n)]
            expected = {(i, j, k): sum(u[i]*v[j]*w[k] for u, v, w in rows)
                        for i, j, k in product(range(n), repeat=3)}
            assert contraction(rows, codes[:n*n]) == expected


def integrated():
    """Feed real snapshot products through the two-colour derivative."""
    domain = set(range(7))
    f, g, e = map(frozenset, [(0, 1, 2), (3, 4, 6), (3, 4, 5)])
    mixed = frozenset([0, 3, 4])
    counts = Counter()
    for seq in ([f, g], [mixed, f], [g, mixed, f], [f, mixed, g]):
        base = set(subsets(domain, 3))-set(seq)-{e}
        weights, table = dictionary([*seq, e], len(seq))
        cur, rows = set(base), []
        for i, a in enumerate(seq):
            cur.add(a)
            born = {c for c in maximal(all_faces(domain, cur, 3)) if a <= c}
            mask = {b for b in seq[:i] if any(b <= c for c in born)}
            for box in boxes(domain, a, born, mask):
                rows.append([[int(x in part)*(weights[a] if j == 0 else 1)
                              for x in range(7)] for j, part in enumerate(box)])
        codes = list(product(range(7), [0, 1, 3, 4]))
        total = Counter()
        for start in range(0, len(rows), len(codes)):
            block = rows[start:start+len(codes)]
            total.update(contraction(block, codes[:len(block)]))
        for q in subsets(domain, 3):
            wanted = {a for a in seq if not a & q and clean(base, 3, q, a)}
            assert table[total[tuple(sorted(q))]] == wanted
            if q == e:
                counts[bool(wanted)] += 1
    assert all(counts[key] for key in [True, False])


def exponents():
    def entropy(x):
        return -x*log2(x)-(1-x)*log2(1-x)

    a, b = 2+2*entropy(1/150), 1+2*entropy(1/75)
    c = 3-b
    assert b > a*c/(a+c)
    assert (a+b+c)/2+(a*b/c+a*c/b+b*c/a)/4 < 3.957
    beta = F(1327, 2000)
    assert 6/(13-F(3957, 1000)) < beta < F(2, 3)
    for p in range(4, 501):
        a, c, r = p//2, p-p//2, F(5*p, 8)
        assert r >= c and a > r*c/(r+c)
        assert (6-F(a, c)-F(c, a))*r*r > 2*p*r+a*c
        assert F(p-2, p) <= r/(1+r) < F(p-1, p)


if __name__ == '__main__':
    rng = Random(8517)
    exponents()
    arithmetic(rng)
    integrated()
    print('PASS. 32 signed contractions and 4 integrated batches.', dict(streams(rng)))
