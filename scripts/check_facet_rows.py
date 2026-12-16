"""Differential checks for docs/FACET-ROWS.md. No external packages."""

from copy import deepcopy
from itertools import combinations, product
from random import Random

from facet_rows import FacetIndex, host, seeds, subsets
from check_caps import labels, butterflies
from check_bipartite import core


def all_faces(domain, records, p):
    # Level-wise expansion from records, independent of the index.
    out = {i: set(subsets(domain, i)) for i in range(1, p)}
    out[p] = set(records)
    k = p
    while out[k]:
        out[k+1] = {a | {v} for a in out[k] for v in domain - a
                    if all(t in out[k] for t in subsets(a | {v}, k))}
        k += 1
    return out


def maximal(faces):
    nonmax = {t - {v} for layer in faces.values() for t in layer for v in t}
    return set().union(*faces.values()) - nonmax


def star(edges, x):
    return {e - {x} for e in edges if x in e}


def move(index, edges, e, x, peer):
    assert e not in edges and star(edges | {e}, x) == star(edges | {e}, peer)
    old, new = [maximal(all_faces(index.points, rec, index.p))
                for rec in (edges, edges | {e})]
    prev = index.changes and index.changes.copy()
    out = index.insert(e, x, peer)
    if len(new - old) > index.cap:
        assert out is None
        return
    for got, want in zip(out, (new - old, old - new)):
        assert set(got) == want and len(got) == len(want)
    if prev:
        for v in index.points:
            assert index.delta(v) == (prev[v] + sum(v in s for s in new)
                                      - sum(v in s for s in old))


def histories():
    def visit(index, edges, choices):
        count = 0
        for e in choices:
            for x in e:
                for r in index.points - e:
                    if star(edges | {e}, x) != star(edges, r):
                        continue
                    nxt = deepcopy(index)
                    move(nxt, edges, e, x, r)
                    count += 1 + visit(nxt, edges | {e}, choices - {e})
        return count

    total = 0
    for p, n in [(2, 4), (3, 4)]:
        domain = set(range(n))
        choices = set(subsets(domain, p))
        for initial in seeds(choices, len(choices)):
            for cap in (1, 2):
                total += visit(FacetIndex(domain, p, initial, cap), set(initial),
                               choices - initial)
    for cap in range(1, 7):
        domain = set(range(cap + 4))
        a, b, x, z = 0, 1, 2, cap + 3
        edges = {frozenset((a, b)), frozenset((z, 3))}
        edges.update(frozenset((i, j)) for i in (a, b, x) for j in domain - {a,b,x,z})
        index = FacetIndex(domain, 2, edges, cap)
        for v in range(4, cap + 3):
            e = frozenset((z, v))
            move(index, edges, e, v, 3)
            edges.add(e)
        move(index, edges, frozenset((b,x)), x, a)
        assert sum(not index.bucket[v] for v in index.links[frozenset((a,b))]) == cap-1

    # A link with two incomparable extensions overflows. A later edit
    # still lists both changes, but the cumulative counters are invalid.
    initial = {frozenset(e) for e in [(0,1), (0,2), (0,3), (1,2), (1,3),
                                      (4,2), (4,3), (5,6)]}
    index = FacetIndex(range(8), 2, initial, 1)
    e = frozenset((4,1))
    move(index, initial, e, 4, 0)
    assert index.changes is None
    move(index, initial | {e}, frozenset((7,6)), 7, 5)
    try:
        index.delta(6)
    except ValueError:
        pass
    else:
        raise AssertionError("stale local counts after overflow")

    rng = Random(43)
    for p in [2, 3, 4]:
        domain = set(range(7))
        for _ in range(60):
            e = frozenset(range(p))
            peer = p
            records = {s for s in subsets(domain - {0}, p) if rng.random() < .75}
            records.add(e - {0} | {peer})
            records.update([s - {peer} | {0} for s in records if peer in s])
            records.remove(e)
            move(FacetIndex(domain, p, records, rng.randint(1, 3)), records, e, 0, peer)
    return total


def profile(faces, r, s):
    return labels(faces[r], [frozenset(subsets(f, r)) for f in faces[s]])


def joint(faces, p, r, accept):
    live = faces[r]
    pairs = [(k, set(subsets(w, r))) for k in range(max(p,r+1), max(p,r+1)+2)
             for w in faces[k]]
    while True:
        count = {x: [0] * (max(faces)+1) for x in live}
        for k, req in pairs:
            if req <= live:
                for x in req:
                    count[x][k] += 1
        nxt = {x for x in live if accept(count[x])}
        if nxt == live:
            return nxt
        live = nxt


def ranks():
    checks = 0
    for p in (2, 3):
        domain, records, steps = host(p, [{0}, {1}], width=2)
        old = all_faces(domain, records, p)
        for e, x, r, pad in reversed(steps):
            records.add(e)
            new = all_faces(domain, records, p)
            assert star(records, x) == star(records, r)
            assert maximal(new) == maximal(old) | {e | pad}
            assert e | pad not in maximal(old)
            # Larger witnesses and objects live entirely in the fixed pool.
            for i in range(1, p+2):
                for j in range(max(i+1,p), p+3):
                    before, after = [profile(g,i,j) for g in (old,new)]
                    assert before.items() <= after.items()
                    checks += 1
                j = max(i+1,p)
                for t in (1, 3, 7, 14):
                    for predicate in (lambda c: c[j] >= t and c[j+1] > 0,
                                      lambda c: c[j] + 2*c[j+1] >= t,
                                      lambda c: c[j] >= t or c[j+1] >= 2):
                        assert joint(old,p,i,predicate) == joint(new,p,i,predicate) & old[i]
                        checks += 1
            old = new
    return checks


def directed_and_signed():
    from check_clones import directed, mirror

    def quotas(vertices, red, blue, a, b):
        s = set(vertices)
        while True:
            t = {x for x in s if sum((x,y) in red for y in s) >= a and
                 sum((x,y) in blue for y in s) >= b}
            if t == s:
                return t
            s = t

    domain, edges, steps = host(2, [{0}, {1}], width=3)
    forward = [(x,next(iter(e - {x}))) for e,x,_,_ in steps]
    black = mirror({tuple(e) for e in edges})
    arcs = black | {(v,u) for u,v in forward}
    negative = mirror({('extra',v) for v in domain})
    for (x,y), (_,_,peer,_) in zip(forward, steps):
        after = arcs | {(x,y)}
        pos = black | {(x,y), (y,x)}
        for u,v in ((0,1),(1,0)):
            star_at = lambda z: {e[v] for e in after if e[u] == z}
            assert star_at(x) == star_at(peer)
        for a,b in product(range(len(domain)+1), repeat=2):
            assert directed(arcs,a,b) == directed(after,a,b) & arcs
            assert quotas(domain,arcs,{(j,i) for i,j in arcs},a,b) == quotas(
                domain,after,{(j,i) for i,j in after},a,b)
            signed = domain | {'extra'}
            assert quotas(signed,black,negative,a,b) == quotas(signed,pos,negative,a,b)
        arcs, black = after, pos



def rectangles():
    left, right = set(range(4)), set(range(4,10))
    def maximal_pairs(edges):
        out = set()
        for a in seeds(left, len(left)):
            b = frozenset(j for j in right if all((i,j) in edges for i in a))
            if all(any((i,j) not in edges for j in b) for i in left - a):
                out.add(a | b)
        return out

    for t in seeds({4,5}, 2):
        cols = t | {6,7}
        old = set(product([0,1], cols)) | set(product([2,3], [8,9]))
        new = old | {(0,8)}
        for a,b in product(range(2,8), range(2,6)):
            assert core(old,a,b) == core(new,a,b)
        assert labels(old,butterflies(old)).items() <= labels(new,butterflies(new)).items()
        before, after = map(maximal_pairs, (old, new))
        assert before <= after and after - before == {cols | frozenset((0,8)),
                                                        frozenset((0,2,3,8))}
    for old in seeds(list(product(range(3), range(4,7))), 9):
        before = maximal_pairs(old)
        for x,y in set(product(range(3), range(4,7))) - old:
            added = old | {(x,y)}
            row = lambda i: {b for a,b in added if a == i}
            if any(row(z) == row(x) for z in left - {x}):
                after = maximal_pairs(added)
                assert {s - {x} for s in after - before} <= before - after


if __name__ == "__main__":
    print("Exhaustive prefixes", histories(), flush=True)
    print("Profile comparisons", ranks(), flush=True)
    directed_and_signed()
    rectangles()
    print("PASS. Facet index, row histories and biclique pairs.")
