"""Block-specific failed tests and the recursive fixed-rank enumerator.

The lower-bound instance only constructs the small forbidden sets. The
exponential list of boxes is optional and intended for duality tests.
"""
from collections import deque
from itertools import combinations, product

from enumerate_delta import greedy, pairs, prefix


def enumerate_rank(vertices, bans, r, required=frozenset()):
    """List maximal independent sets containing required, without repeats."""
    if r < 2:
        raise ValueError("expected rank at least two")
    vertices = frozenset(vertices)
    if not required <= vertices:
        return
    H = frozenset(e-required for e in bans if e <= vertices)
    if frozenset() in H:
        return
    if any(len(e) > r for e in H):
        raise ValueError("rank bound violated")
    V = vertices-required-{next(iter(e)) for e in H if len(e) == 1}
    H = frozenset(e for e in H if e <= V)
    if r == 2:
        graph = pairs(lambda i, j: frozenset((i, j)) not in H)
        for t in prefix(V, *graph):
            yield t | required
        return

    def ok(t):
        return not any(e <= t for e in H)

    order = sorted(V)
    start = greedy(ok, order, frozenset())
    queue = deque([start])
    seen = {start}
    yield start | required
    while queue:
        s = queue.popleft()
        for x in V-s:
            link = {e-{x} for e in H if x in e and e-{x} <= s}
            for a in enumerate_rank(s, link, r-1):
                u = greedy(ok, order, a | {x})
                if u not in seen:
                    seen.add(u)
                    queue.append(u)
                    yield u | required


class Fibers:
    """Explicit blocks with injective coefficient vectors and test sets."""

    def __init__(self, blocks, coefficients, tests, rank):
        self.blocks = tuple(map(frozenset, blocks))
        self.V = frozenset().union(*self.blocks)
        self.tests = tuple(map(frozenset, tests)) + self.blocks
        self.rank = rank
        if rank < 3 or sum(map(len, self.blocks)) != len(self.V):
            raise ValueError("invalid rank or intersecting blocks")
        for block in self.blocks:
            if not block or len({tuple(coefficients[v]) for v in block}) != len(block):
                raise ValueError("block needs distinct choices")
            if any(len(coefficients[v]) != rank-1 for v in block):
                raise ValueError("wrong coefficient count")
        self.labels = [{v: sum(c*j**i for i, c in enumerate(coefficients[v]))
                        for v in self.V} for j in range(1, len(self.tests)+1)]

    def face(self, s):
        missed = [label for test, label in zip(self.tests, self.labels) if not s & test]
        for block in self.blocks:
            part = s & block
            if len(part) > 1 and not any(len({label[v] for v in part}) == 1
                                         for label in missed):
                return False
        return True

    def solution(self, s):
        return (all(len(s & b) == 1 for b in self.blocks)
                and all(s & test for test in self.tests))

    def forbidden(self):
        return {e for k in range(2, self.rank+1)
                for e in map(frozenset, combinations(self.V, k)) if not self.face(e)}

    def boxes(self):
        """Decode all boxes, merging identical partial unions of matched and blocked vertices."""
        alphabet = {0}.union(*(set(a.values()) for a in self.labels))
        states = {(frozenset(), frozenset())}
        for block in self.blocks:
            choices = {(frozenset(v for v in block if self.labels[j][v] == z), self.tests[j])
                       for j, z in product(range(len(self.tests)), alphabet)}
            states = {(a | matched, b | blocked) for a, b in states for matched, blocked in choices}
        yield from {a-b for a, b in states}


def from_cnf(n, clauses, r, bits):
    """Number variables 0..n-1. A literal (i,b) asks for assignment[i]=b."""
    q = 1 << bits
    width = bits * (r-1)
    blocks, coeff, partial = [], {}, {}
    for lo in range(0, n, width):
        size = min(n-lo, width)
        block = set()
        for word in range(1 << size):
            v = len(coeff)
            block.add(v)
            coeff[v] = [(word >> (bits*j)) % q for j in range(r-1)]
            partial[v] = {(lo+i, word >> i & 1) for i in range(size)}
        blocks.append(block)
    tests = [{v for v, labels in partial.items() if labels & c} for c in clauses]
    return Fibers(blocks, coeff, tests, r), partial
