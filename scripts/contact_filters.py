"""Venn cardinalities and the two complete multipartite components.

The analytic size bound in docs/CONTACT-FILTERS.md is deliberately loose.
Use symbolic counts at that size and materialize only small instances.
"""

from collections import Counter
from itertools import combinations, product
from math import comb, prod


def shapes(p):
    return {(a,b,c) for a in range(1,p) for b in range(a,p)
            for c in range(b,p) if b+c <= p}


def passes(allowed):
    w = min(map(sum, allowed))
    return (1,1,w-2) in allowed


def signature(e, f, g):
    if e & f & g:
        return None
    a = tuple(sorted(map(len, (e & f, e & g, f & g))))
    return a if a[0] else None


def internal(dims):
    """Unordered pairs relative to one fixed transversal, by shape."""
    counts = Counter()
    for word in product(range(4), repeat=len(dims)):
        sig = tuple(sorted(word.count(i) for i in range(3)))
        if sig[0]:
            counts[sig] += prod((n-1)*(n-2 if k == 3 else 1)
                                for n,k in zip(dims,word))
    assert all(v % 2 == 0 for v in counts.values())
    return Counter({s: v//2 for s,v in counts.items()})


def contact(p, h):
    """Ways for a second arm at a different prescribed root to meet one arm."""
    return Counter({(1,1,j): comb(p-1,j)*(h-1)**(p-1-j) for j in range(1,p)})


def times(counter, n):
    return Counter({k: v*n for k,v in counter.items()})


def counts(p, q, h):
    """Threshold, surviving arm baseline, connector floor and one root pair."""
    one = contact(p, h)
    arm = internal([2*q]+[h]*(p-1)) + times(one, q**(p-1))
    left = internal([q]+[h]*(p-1))
    pair = times(one, h**(p-1))
    connector = internal([q]*p) + pair
    return arm, left, connector, pair


def sizes(p, n):
    c = (4*p)**(4*p)
    q = 4*c*c*n
    return q, 4*c*c*q


def component(p, roots, q, h, label=0):
    """Return edge -> elimination round. Roots must be distinct, at most q."""
    def part(k, length):
        return [(label,k,i) for i in range(length)]

    a = list(roots) + part('a', q-len(roots))
    assert len(set(a)) == len(a) == q
    b = part('b', q)
    tail = [part(i,h) for i in range(p-1)]
    rest = [part(i+p,q) for i in range(p-2)]
    edges = {}
    for axis, stage in ((a,1), (b,0)):
        for row in product(axis, *tail):
            edges[frozenset(row)] = stage
    for row in product(a,b,*rest):
        edges[frozenset(row)] = 2
    return edges


def lift(p, sig, pairs):
    """Tripartite vertex names are (part, index), part in {0,1,2}."""
    assert sig in shapes(p)
    out = {}
    for e in pairs:
        a,b = sorted(e)
        assert a[0] != b[0]
        body = {(v,j) for v in e for j in range(sig[v[0]])}
        out[frozenset(e)] = frozenset(body | {('pad',a,b,j) for j in range(p-len(body))})
    return out
