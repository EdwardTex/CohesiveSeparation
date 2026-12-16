"""Single-quota switches, applied to a bipartite gate and a uniform ring."""
from itertools import count, combinations, product
from bipartite_gates import incidence
from check_bipartite import adj, core as bicore
from check_caps import labels
from uniform_hosts import core as ring


def gates(bits):
    return [[[7]]] + [[[0]] if b else [[]] for b in bits] + [[[1, 2]], [[3], [4]], [[5, 6]]]


def bi(bits, a, b, mode):
    edges, keys, marks, old = incidence(gates(bits), [0], a, b)
    _, v = keys[0]
    src, = {x for x, y in edges if y == v} & old
    # Discard the spare deficient column in the general purpose host.
    _, allcols = adj(edges)
    edges = {(x, y) for x, y in edges if len(allcols[y]) >= b and (y != v or x == src)}
    ids = count(max(max(e) for e in edges)+1)
    cols = []
    for _ in range(a+1):
        rows = [next(ids) for _ in range(b)]
        block = [next(ids) for _ in range(a)]
        edges.update(product(rows, block))
        cols.append(block[0])
    group = [next(ids) for _ in range(b-(mode == 'global'))]
    s = next(ids)
    if mode == 'global':
        edges.add((rows[0], s))
    for x in group:
        edges.add((x, v))
        if mode != 'raw':
            edges.add((x, s))
        edges.update(product([x], cols[:a if mode == 'raw' else a-2]))
    key = group[0], v if mode == 'raw' else s
    assert len({frozenset(y for x, y in edges if x == i) for i in group}) == 1
    if mode != 'raw':
        L, R = adj(edges-{key})
        for i, j in product(range(2, a+2), range(2, b+2)):
            actual = set.union(*bicore(edges-{key}, i, j))
            if i > a or j > b:
                assert not actual
            elif (i, j) == (a, b):
                stable = set(L)-old-set(group)
                assert actual == stable | {c for c in R if len(R[c] & stable) >= b}
            else:
                expected = {x for x in L if len(L[x]) >= i} | {y for y in R if len(R[y]) >= j}
                assert actual == expected
    before = set.union(*bicore(edges-{key}, a, b))
    after = set.union(*bicore(edges, a, b))
    return before, after, marks[0], v


def hyper(bits, p, b, mode):
    H, keys, marks, base = ring(gates(bits), p, b, [])
    # The first contact is the private one used five consecutive times.
    v, s = max(max(e) for e in H)+1, max(max(e) for e in H)+2
    assert 0 in keys[0]
    H.remove(keys[0])
    H.add((keys[0]-{0}) | {v})
    pool = list(range(s+1, s+1+p+b))
    H |= set(map(frozenset, combinations(pool, p)))
    pads = list(combinations(pool, p-1))
    group = range(pool[-1]+1, pool[-1]+1+b-(mode == 'global'))
    if mode == 'global':
        H.add(frozenset((s, *pads[0])))
    for x in group:
        H.add(frozenset([x, v, *pool[:p-2]]))
        if mode != 'raw':
            H.add(frozenset([x, s, *pool[:p-2]]))
        H |= {frozenset((x, *t)) for t in pads[:b if mode == 'raw' else b-2]}
    key = frozenset([group[0], v if mode == 'raw' else s, *pool[:p-2]])
    assert len({frozenset(e-{x} for e in H if x in e) for x in group}) == 1
    domain = set().union(*H)
    before = labels(domain, H-{key})
    after = labels(domain, H)
    if mode != 'raw':
        assert all(before[x] == b-1 for x in base | set(group) | {v, s})
    return ({x for x in domain if before[x] >= b},
            {x for x in domain if after[x] >= b}, marks[0], v)


def check(construct, params):
    cases = 0
    for a, b in params:
        for bits in product((0, 1), repeat=4):
            yes = bool(bits[0] or bits[1] or (bits[2] and bits[3]))
            for mode in ('global', 'member', 'raw'):
                pre, post, output, v = construct(bits, a, b, mode)
                assert pre <= post and (output in post) == yes
                if mode == 'raw':
                    assert (v in pre) == yes and (v in post)
                    assert (post == pre) == yes
                else:
                    assert output not in pre
                    if mode == 'global':
                        assert bool(post-pre) == yes
                cases += 1
    return cases


if __name__ == '__main__':
    print('PASS', check(bi, [(2, 3), (2, 4), (3, 3), (3, 4), (4, 4)]), 'bipartite switches')
    print('PASS', check(hyper, [(3, 2), (3, 3), (4, 2), (4, 3)]), 'uniform switches')
