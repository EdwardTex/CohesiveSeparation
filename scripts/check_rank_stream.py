"""Check every suspension against an explicit oracle, including nested links."""
from itertools import product
from random import Random

from check_delta import subsets
from check_fiber_rank import maxima
from rank_stream import RankStream, JointStream
from masked_pairs import encode


def oracle(V, H):
    return maxima(V, lambda S: not any(e <= S for e in H))


def static(V, H, r, req=frozenset()):
    stream = RankStream(V, H, r, req)
    W = {s for s in oracle(V, H) if req <= s}
    seen = set()
    assert not any(stream.seen(s) for s in W)
    for X in stream:
        assert X not in seen and X in W
        seen.add(X)
        assert seen == {s for s in W if stream.seen(s)}, (V, H, req, seen, X, stream.path)
        assert 2**len(stream.finished) <= stream.count+1
    assert seen == W and stream.count == len(W)
    assert all(stream.seen(s) for s in W)
    return len(stream.finished)


def dynamic(V, old, new, r):
    P, Q = oracle(V, old), oracle(V, new)
    want = {('-', s) for s in P-Q} | {('+', s) for s in Q-P}
    stream = JointStream(V, r, old, new)
    got = list(stream)
    assert len(got) == len(want) and set(got) == want, (V, old, new, got, want)
    assert 2**len(stream.finished) <= stream.count+1
    return len(stream.finished)


if __name__ == '__main__':
    rng = Random(76)
    a = b = x = y = 0
    for n in range(2, 10):
        V = frozenset(range(n))
        for j in range(45):
            r = rng.randint(2, 6)
            H = {e for e in subsets(V) if 2 <= len(e) <= r and rng.random() < .15}
            req = frozenset(rng.sample(sorted(V), j % 3))
            x += static(V, H, r, req)
            a += 1
            if j % 2 == 0:
                Q = {e for e in subsets(V) if 2 <= len(e) <= r and rng.random() < .12}
                y += dynamic(V, H, Q, max(3, r))
                b += 1
    V = frozenset(range(3))
    families = list(subsets([e for e in subsets(V) if len(e) >= 2]))
    for H, Q in product(families, repeat=2):
        y += dynamic(V, H, Q, 3)
        b += 1
    for r in range(3, 7):
        V = frozenset(range(2+r))
        H = {frozenset({2*i, 2*i+1}) | (V-set(range(4))) for i in (0, 1)}
        x += static(V, H, r)
        a += 1
    for n in (3, 4, 5):
        for clauses in ([], [[]], [[1, 2]], [[1], [-1]], [[1], [2, 3]]):
            V, old, new, _ = encode(n, clauses)
            y += dynamic(V, old, new, 3)
            y += dynamic(V, new, old, 3)
            b += 2
    assert x and y
    print(f'PASS. {a} static, {b} mixed, {x} static shortcuts, {y} mixed shortcuts.')
