"""Check the local recurrence directly on clique links, including short facets."""
from collections import Counter
from itertools import combinations, product
from random import Random


def lower(d, q, k):
    h = (k-1).bit_length()
    values = [k]
    for i in range(1, d+1):
        fork = 2*values[-1] + (1 if i == 1 else values[-2])
        values.append(min(fork, 2**(i+h)) if h <= q else fork)
    return values[-1]


def facets(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)

    def visit(face, todo, done):
        if not todo and not done:
            yield tuple(sorted(face))
        while todo:
            x = todo.pop()
            yield from visit(face+[x], todo & adj[x], done & adj[x])
            done.add(x)

    return list(visit([], set(range(n)), set()))


def peel(rows, d, k):
    while rows:
        freq = Counter(key for row in rows for key in combinations(row, d))
        good = [r for r in rows if all(freq[x] >= k for x in combinations(r, d))]
        if len(rows) == len(good):
            return rows
        rows = good
    return []


def check(n, edges):
    faces = facets(n, edges)
    t = max(map(len, faces))
    rows = [w for w in faces if len(w) == t]
    cases = 0
    for d in range(1, t):
        for k in range(2, len(rows)+1):
            live = peel(rows, d, k)
            if not live:
                break
            assert len(faces) >= lower(d, t-d, k)
            assert len(live) >= k * 2**d
            cases += 1
    return cases


def main():
    cases = graphs = 0
    for n in range(1, 7):
        pairs = list(combinations(range(n), 2))
        for flags in product(range(2), repeat=len(pairs)):
            edges = [e for e, f in zip(pairs, flags) if f]
            cases += check(n, edges)
            graphs += 1
    rng = Random(124)
    for n in range(7, 14):
        for _ in range(200):
            edges = [e for e in combinations(range(n), 2) if rng.random() < .78]
            cases += check(n, edges)
    for q in range(2, 7):
        edges = [(i,j) for i,j in combinations(range(5+q), 2)
                 if j >= 7 or j-i not in (1, 6)]
        rows = facets(5+q, edges)
        assert len(peel(rows, 1, 3)) == len(rows) == lower(1, q, 3) == 7
    for k in range(2, 1001):
        h = (k-1).bit_length()
        for d in range(5, 13):
            assert lower(d, h, k) == 2**(d+h)
    for d in range(1, 7):
        for h in range(1, 5):
            n = 2*(d+h)+1
            rows = facets(n, [(i,j) for i,j in combinations(range(n), 2) if i//2 != j//2])
            assert len(peel(rows, d, 2**(h-1)+1)) == len(rows) == 2**(d+h)
    print(f'PASS. {graphs} labelled graphs through six vertices, 1400 sampled graphs, '
          f'{cases} positive local tests, padded cycles and binary products.')


if __name__ == '__main__':
    main()
