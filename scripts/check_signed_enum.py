"""Powerset comparison on every signed graph up to four labeled vertices."""
from itertools import combinations, product

from signed_enum import maximal


def truth(n, edges, neg, truss, k, r):
    universe = sorted(edges) if truss else list(range(n))
    found = set()
    for length in reversed(range(len(universe)+1)):
        for t in combinations(universe, length):
            S = frozenset(t)
            if any(S <= T for T in found):
                continue
            if truss:
                def viable(e):
                    a, b = e
                    plus = minus = 0
                    for z in range(n):
                        x, y = tuple(sorted((a, z))), tuple(sorted((b, z)))
                        if x in S and y in S:
                            if (x in neg) ^ (y in neg) ^ (e in neg):
                                minus += 1
                            else:
                                plus += 1
                    return plus >= k and minus <= r
            else:
                def viable(x):
                    inc = {tuple(sorted((x, y))) for y in S-{x}} & edges
                    return len(inc-neg) >= k and len(inc & neg) <= r
            if all(map(viable, S)):
                found.add(S)
    return found


def tight(k, b, truss, frozen):
    edges, neg, n = set(), set(), 0
    for _ in range(b):
        if truss:
            for i in range(3):
                group = [n+i, n+(i+1) % 3] + list(range(n+3+i*k, n+3+(i+1)*k))
                edges.update(combinations(sorted(group), 2))
                if i == 0:
                    neg.update((n, y) for y in group[1:])
            n += 3*(k+1)
        elif frozen:
            for i in range(2):
                j = n + 2*i*k
                edges.update(product(range(j, j+k), range(j+k, j+2*k)))
            neg.add((n, n+2*k))
            edges.add((n, n+2*k))
            n += 4*k
        else:
            for i in range(2):
                edges.update(combinations(range(n+i*(k+1), n+(i+1)*(k+1)), 2))
            neg.add((n, n+k+1))
            edges.add((n, n+k+1))
            n += 2*(k+1)
    a = 3 if truss else 2
    if not frozen:
        edges.update(combinations(range(n, n+k+1+truss), 2))
        n += k+1+truss
        switch = n-2, n-1
    elif truss:
        switch = n, n+1
        edges.add(switch)
        n += 2+k
        for x, y in product(switch, range(n-k, n)):
            edges.update(combinations([x, y]+list(range(n, n+k)), 2))
            n += k
    else:
        assert b > 0
        switch = n, n+k
        edges.update(product(range(n, n+k), range(n+k, n+2*k)))
        # Attach through non-conflict vertices of opposite blocks.
        edges.update({(1, n), (2*k+1, n+k)})
        n += 2*k
    if frozen:
        from signed_enum import motifs
        for E in edges, edges-{switch}:
            sites, pos, bad = motifs(n, E, neg, truss)
            assert len(bad) == b
            degrees = {x: 0 for x in sites}
            for f in pos:
                for x in f:
                    degrees[x] += 1
            assert min(degrees.values()) == k
            high = {x for x in sites if degrees[x] > k}
            assert all(sum(x in f and set(f) <= high for f in pos) <= k for x in high)
            if not truss:
                assert all(sum(x in f for f in bad) == 0 for x in switch)
        adj = [{y for y in range(n) if tuple(sorted((x,y))) in edges} for x in range(n)]
        common = set.intersection(*(adj[x] for x in switch))
        assert len(common) == (k if truss else 0)
        assert all(not adj[x] & common for x in common)
    new = maximal(n, edges, neg, truss, k, 0)
    old = maximal(n, edges-{switch}, neg, truss, k, 0)
    assert len(new-old) == len(old-new) == a**b


def main():
    count = 0
    for n in range(5):
        pairs = list(combinations(range(n), 2))
        for colors in product(range(3), repeat=len(pairs)):
            edges = {e for e, c in zip(pairs, colors) if c != 0}
            neg = {e for e, c in zip(pairs, colors) if c == 2}
            for truss, k, r in product((False, True), range(4), range(3)):
                args = n, edges, neg, truss, k, r
                assert maximal(*args) == truth(*args), args
                count += 1
    for args in product((2, 3, 4), range(5), (False, True)):
        tight(*args, False)
        if args[1] or args[2]:
            tight(*args, True)
    print(f"PASS. {count} signed cases and 57 sharp change bounds (27 frozen).")


if __name__ == "__main__":
    main()
