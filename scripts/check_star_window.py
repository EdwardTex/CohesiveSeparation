"""Cross-check local window indices and the temporal level-two reduction."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product, count
from random import Random

from star_window import Member, Window, edge, masks, peel

rng = Random(41)


def check_masks():
    cases = 0
    for size in range(9):
        for times in combinations_with_replacement(range(6), size):
            E = {(0, j+1, t) for j, t in enumerate(times)}
            for B, d in product(range(2, 6), range(3)):
                assert masks(list(times), B, d) == {i-1 for _, i, _ in peel(E, B, d, 0)}
                cases += 1
    return cases


def signature(E, x):
    return {(a if b == x else b, t) for a, b, t in E if x == a or x == b}


def back(E, V, peers):
    stars = {x: signature(E, x) for x in V}
    for x in V:
        others = [r for r in V if r != x and stars[x] == stars[r]]
        if len(others) >= peers:
            for z, t in sorted(stars[x]):
                yield x, z, t, others[0]


def replay(E, V, steps, B, d, member):
    stream = Member(V, E, B, d) if member else Window(E, B, d)
    E = E.copy()
    results = []
    for x, z, t, r in steps:
        e = edge(x, z, t)
        assert e not in E
        old = peel(E, B, d)
        E.add(e)
        assert signature(E, x) == signature(E, r)
        new = peel(E, B, d)
        out = stream.insert(x, z, t, r)
        if member:
            assert new == {f for f in E if stream.query(f)}
            results.append('member')
            continue
        assert out == bool(new-old-{e})
        results.append('hit' if out else 'miss')
        if out:
            break
        assert new == stream.live
        local = {(v, f) for v in V for f in peel(E, B, d, v)}
        assert local == stream.flag
        assert Counter(v for v, _ in local) == stream.count
        assert Counter(v for f in new for v in f[:2]) == stream.total
    return results


def histories():
    counts = Counter()
    # Every two-time four-vertex snapshot is tried as the last graph.
    V = range(4)
    records = [(x, y, t) for x, y in combinations(V, 2) for t in range(2)]
    for mask in range(1 << len(records)):
        E = {e for i, e in enumerate(records) if mask >> i & 1}
        for peers in (1, 2):
            for op in back(E, V, peers):
                initial = E - {edge(*op[:3])}
                counts.update(replay(initial, V, [op], peers+1, 1, False))
                if peers == 2:
                    counts.update(replay(initial, V, [op], 2, 1, True))
    # Long histories can change which endpoint is marked.
    for B, member in product(range(2, 5), (False, True)):
        peers = B-1+member
        V = range(2*peers+5)
        for _ in range(70):
            E = {edge(i, j, t) for j in range(peers+1, len(V)) for t in range(5)
                 if rng.random() < .19 for i in range(peers+1)}
            E |= {edge(i, j, rng.randrange(5)) for i, j in combinations(V[peers+1:], 2)
                  if rng.random() < .35}
            steps = []
            for _ in range(10):
                options = list(back(E, V, peers))
                if not options:
                    break
                op = rng.choice(options)
                E.remove(edge(*op[:3]))
                steps.insert(0, op)
            counts.update(replay(E, V, steps, B, rng.randrange(3), member))
    return counts


def seeded(M, n):
    # Temporal directed wires of radius one. Use trees of degree two
    # in the paper. Here the matrix itself has degree at most two.
    V = count()
    left = [next(V) for _ in range(2*n)]
    right = [next(V) for _ in left]
    E = {edge(a, b, 1) for a, b in zip(left, right)}
    incoming, outgoing = Counter(), Counter()
    for i, j in sorted(M):
        nodes = [right[i]] + [next(V) for _ in range(4)] + [left[n+j]]
        stamps = [2*outgoing[i], 1, 2, 1, 2*incoming[j]]
        assert max(stamps) <= 2
        E.update(edge(a, b, t) for a, b, t in zip(nodes, nodes[1:], stamps))
        outgoing[i] += 1
        incoming[j] += 1
    steps = []
    for i, v in enumerate(left[:n]+right[n:]):
        x, r, b = next(V), next(V), next(V)
        E.update([edge(v, r, 1), edge(r, b, 1), edge(b, x, 1)])
        if i < n:
            steps.append((x, v, 1, r))
        else:
            E.add(edge(x, v, 1))
    return E, steps, [edge(a, b, 1) for a, b in zip(left[n:], right[n:])]


def paths():
    cases = 0
    n = 2
    for bits in range(16):
        M = {(i, j) for i, j in product(range(n), repeat=2) if bits >> (2*i+j) & 1}
        base, steps, probes = seeded(M, n)
        for mask in range(4):
            E = base | {edge(*s[:3]) for i, s in enumerate(steps) if mask >> i & 1}
            for i, (x, z, _, r) in enumerate(steps):
                if mask >> i & 1:
                    assert signature(E, x) == signature(E, r)
            L = peel(E, 2, 1)
            for j, p in enumerate(probes):
                assert (p in L) == any(mask >> i & 1 and (i, j) in M for i in range(n))
                cases += 1
    return cases


if __name__ == '__main__':
    print('PASS', paths(), 'temporal two-core seeded probes')
    print('PASS', check_masks(), 'ordered local windows')
    print('PASS', histories(), 'online steps')
