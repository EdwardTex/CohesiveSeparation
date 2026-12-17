"""Exact product parameter and finite-alphabet reduction for mixed rank."""
from itertools import product
from math import prod

from masked_pairs import minimal, masks


def weight(V, r, old, new):
    P, Q = (minimal(V, r, h) for h in (old, new))
    return max((prod(map(len, edges)) for left, right in ((P, Q), (Q, P))
                for edges in masks(V, left, right).values()), default=1)


def digits(q, n, tests):
    """A test is an OR of equalities (position, value), both zero based."""
    if n < 2 or q < 2:
        raise ValueError("need two positions and two values")
    blocks = [frozenset(range(q*i, q*(i+1))) for i in range(n)]
    X = frozenset(range(q*n))
    permanent = set()
    for z, test in enumerate(tests, q*n):
        permanent.update(e | {z} for e in blocks)
        for i, v in test:
            if not (0 <= i < n and 0 <= v < q):
                raise ValueError("invalid digit test")
            permanent.update((blocks[i]-{q*i+v}) | {z, y}
                             for j, block in enumerate(blocks) if j != i for y in block)
    return frozenset(range(q*n+len(tests))), permanent | set(blocks), permanent, X


def group(n, clauses, q, p):
    """Explicit code and invalid tuples. Only for small truncated formulas."""
    if n < 1 or q < 2 or p < 1:
        raise ValueError("bad grouping parameters")
    width = (q**p).bit_length()-1
    groups = (n+width-1)//width
    count = groups*p
    tests = []

    def reject(indices, values):
        return frozenset((i, v) for i, x in zip(indices, values) for v in range(q) if v != x)

    def number(values):
        return sum(x*q**i for i, x in enumerate(values))

    for j in range(groups):
        for values in product(range(q), repeat=p):
            if number(values) >= 2**min(width, n-width*j):
                tests.append(reject(range(p*j, p*(j+1)), values))
    for clause in clauses:
        if any(not 1 <= abs(x) <= n for x in clause):
            raise ValueError("bad literal")
        indices = sorted({(abs(x)-1)//width for x in clause})
        for values in product(range(q), repeat=p*len(indices)):
            codes = {j: number(values[i*p:(i+1)*p]) for i, j in enumerate(indices)}
            if not any(bool(codes[(abs(x)-1)//width] & (1 << ((abs(x)-1) % width)))
                       == (x > 0) for x in clause):
                tests.append(reject([p*j+i for j in indices for i in range(p)], values))
    return count, tests


def split(n, clauses, w):
    """Return a truncated instance and whether a discarded case is satisfiable."""
    if w < 1:
        raise ValueError("positive truncation width required")
    clean = [sorted(set(c), key=abs) for c in clauses if not set(c) & {-x for x in c}]
    for c in clean:
        if len(c) <= w:
            continue
        fixed = {abs(x): x < 0 for x in c[:w]}
        free = sorted(set(range(1, n+1))-fixed.keys())
        for bits in product((False, True), repeat=len(free)):
            assignment = fixed | dict(zip(free, bits))
            if all(any(assignment[abs(x)] == (x > 0) for x in row) for row in clean):
                return None, True
    return [c[:w] for c in clean], False
