"""Compare the tree criterion, the physical host and the predecessor index."""
from itertools import combinations, product
from math import comb
from random import Random

from check_caps import labels
from check_clones import adj, mirror
from check_frozen_order import count_maximal
from path_index import PathIndex, PathHost, Predecessor, segments

rng = Random(291)


def check_pred():
    for bits in range(10):
        n = 1 << bits
        index = Predecessor(bits)
        values = list(range(n))
        rng.shuffle(values)
        seen = set()
        for v in values:
            seen.add(v)
            index.insert(v)
            for q in (-1, v, rng.randrange(n), n):
                assert index.pred(q) == max((x for x in seen if x <= q), default=None)


def predecessor():
    # Three possibilities per point. Absent, blue or red.
    n = 8
    for word in product((-1, 0, 1), repeat=n):
        keys = [(i, c) for i, c in enumerate(word) if c != -1]
        red = set(segments(n, keys))
        for q in (1, 2, 4):
            index = PathIndex(n, q)
            for row in red:
                for _ in range(max(2, q)-1):
                    assert index.advance(row)
            color = False
            for x, c in enumerate(word):
                if c != -1:
                    color = bool(c)
                assert index.advance(2*n+2*x) == color
                i, hits = n+x, 0
                while i:
                    hits += i in red
                    i //= 2
                assert hits == int(color)


def all_faces(N, V):
    out = []
    def visit(face, remaining):
        for x in sorted(remaining):
            W = face + (x,)
            if len(W) > len(out):
                out.append([])
            out[len(W)-1].append(W)
            visit(W, {y for y in remaining & N[x] if y > x})
    visit((), V)
    return out


def levels(faces, d, k):
    return labels(faces[d-1], (set(combinations(W, d)) for W in faces[d+k-1]))


def tree():
    total = 0
    for size in (2, 4):
        host = PathHost(size, 1, exterior=False)
        N = adj(mirror(host.edges))
        depth = size.bit_length()+1
        masks = range(128) if size == 2 else [rng.randrange(1 << 15) for _ in range(300)]
        for mask in masks:
            doubled = {i for i in host.tree if (mask >> (i-1)) & 1}
            vertices = host.active | {host.tree[i][1] for i in doubled}
            faces = all_faces(N, vertices)
            assert len(faces) == depth
            def score(x):
                return sum((x >> j) in doubled for j in range(1, depth))
            bound = max(score(x) for x in range(2*size, 4*size))
            for d in range(1, depth):
                for k in range(1, depth-d+1):
                    a = levels(faces, d, k)
                    baseline = comb(depth-d, k)
                    assert min(a.values()) >= baseline
                    assert (max(a.values()) > baseline) == (bound >= d)
                    if bound >= d:
                        assert any(val > baseline and set(X) <= host.active
                                   for X, val in a.items())
            total += 1
    return total


def certify(faces, d, target, stage):
    # For any increasing P, an accepted object may use all objects with
    # larger profiles. A rejected object loses earlier rejected batches.
    objects = faces[d-1]
    tiers = {X: tuple(target(X, k) for k in range(1, len(faces)-d+1)) for X in objects}
    def le(a, b):
        return all(u <= v for u, v in zip(a, b))
    for k, witnesses in enumerate(faces[d:], 1):
        low = dict.fromkeys(objects, 0)
        high = dict.fromkeys(objects, 0)
        for W in witnesses:
            parts = list(combinations(W, d))
            for X in parts:
                if all(le(tiers[X], tiers[Y]) for Y in parts):
                    low[X] += 1
                if all(stage(X) <= stage(Y) or not le(tiers[Y], tiers[X]) for Y in parts):
                    high[X] += 1
        for X in objects:
            assert high[X] <= target(X, k) <= low[X], (X, k, high[X], target(X, k), low[X])


def joint_check(host, faces, live):
    K = host.K
    leaves = set(host.tree[2]+host.tree[3]) & live
    rows = set(host.tree[1]) & live
    guards = host.tails | host.fronts
    rank = {v: i for i, group in enumerate([host.tails, host.fronts, rows, leaves, host.clique])
            for v in group}
    for d in range(1, len(faces)):
        def target(X, k):
            if set(X) & host.clique or (d == 1 and X[0] in leaves):
                return comb(2*K+1-d, k) if 2*K+1 >= d else 0
            if set(X) & guards or d == 1:
                return 2**k*comb(K+1-d, k)
            return 0
        def stage(X):
            if d == 1:
                return rank[X[0]]
            return int(not set(X) & (host.tails | rows | leaves))
        certify(faces, d, target, stage)



def mixed_links():
    # Enumerate all cliques of a small hub neighbourhood, for all orders.
    # For d=1 check that rows and guards have one common profile,
    # and columns plus F have another. Larger faces are in separate pieces.
    host = PathHost(1, 2, exterior=False)
    H = host.K
    N = adj(mirror(host.edges))
    total = 0
    for mask in range(8):
        live = host.active | {host.tree[i][1] for i in host.tree if mask >> (i-1) & 1}
        faces = all_faces(N, live)
        joint_check(host, faces, live)
        col = set(host.tree[2]+host.tree[3]) & live
        for k in range(1, len(faces)):
            got = levels(faces, 1, k)
            for (x,), level in got.items():
                target = comb(H*2, k) if x in col | host.clique else (2**k)*comb(H, k)
                assert level == target
        for d in range(2, len(faces)):
            for k in range(1, len(faces)-d+1):
                got = levels(faces, d, k)
                for X, value in got.items():
                    if set(X) & host.clique:
                        expected = comb(2*H+1-d, k)
                    elif set(X) & (host.tails | host.fronts):
                        expected = 2**k*comb(H+1-d, k)
                    else:
                        expected = 0
                    assert value == expected
        total += 1
    return total


def signals():
    for q in (1, 2, 3, 5):
        size = 2
        host = PathHost(size, q, exterior=False)
        for bits in product((0, 1), repeat=size):
            N = adj(mirror(host.edges))
            index = PathIndex(size, q)
            for i, x, peer in host.updates(list(enumerate(bits)), range(size)):
                assert x not in N[0]
                N[x].add(0)
                N[0].add(x)
                assert N[x] == N[peer]
                answer = index.advance(i)
                if i >= 2*size:
                    y = (i-2*size)//2
                    assert answer == bool(bits[y])
                    assert count_maximal(N, N[x] & N[0], set()) == (q+1 if bits[y] else min(q, 2))
                elif q == 1:
                    assert count_maximal(N, N[x] & N[0], set()) > q
                else:
                    assert answer and max(q, 2)**host.K > q


def exterior():
    # The full host includes the spare clique and per-group vertex protection.
    for q in (1, 2):
        host = PathHost(1, q)
        N = adj(mirror(host.edges))
        K = host.outer
        b = host.width
        for step in [None]+list(host.updates([(0, 1)], [0])):
            if step:
                _, x, peer = step
                N[x].add(0)
                N[0].add(x)
                assert N[x] == N[peer]
                assert N[0] & N[x] <= host.base
                if step[0] == 2:
                    assert count_maximal(N, N[x] & N[0], set()) == q+1
            assert all(len(N[v]) >= b*K for v in N)
            assert all(len(N[v]) == b*K for v in host.early)
            assert all(len(N[v]-host.early) <= b*K for v in host.late)
            spare = set(range(K))-host.base-{0}
            assert len(spare) == len(host.base)+1
            assert all(not N[0] & spare and host.base <= N[s] for s in spare)


if __name__ == '__main__':
    check_pred()
    predecessor()
    print('PASS 6561 coloured key sets and three budgets')
    print('PASS', tree(), 'tree states including all lower-rank violations')
    print('PASS', mixed_links(), 'padded hub states with all individual levels and joint certificates')
    signals()
    exterior()
    print('PASS physical signals, twins and outer guards')
