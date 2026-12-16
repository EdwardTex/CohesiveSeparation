"""Differential checks for docs/CONTACT-FILTERS.md. No graph packages."""

from collections import Counter, defaultdict
from itertools import combinations, product

from check_caps import labels
from contact_filters import component, contact, counts, lift, passes, shapes, signature, sizes


def triangles(edges):
    # Enumerate unordered pairs of neighbours in the intersection graph.
    seq = list(edges)
    by = defaultdict(set)
    for i,e in enumerate(seq):
        for x in e:
            by[x].add(i)
    for i,e in enumerate(seq):
        neighbours = set().union(*(by[x] for x in e))
        for j in neighbours:
            if j <= i:
                continue
            f = seq[j]
            pair = e & f
            for k in set().union(*(by[x] for x in f-e)) & neighbours:
                if k > j and not pair & seq[k]:
                    yield (e,f,seq[k])


def physical(p, q, h, n, full=False):
    part = component(p,range(n),q,h)
    root = frozenset(range(p))
    if full:
        part[root] = 3
    arm,left,bridge,pair = counts(p,q,h)
    observed = {e: Counter() for e in part}
    tail = {e: Counter() for e in part}
    for tri in triangles(part):
        key = signature(*tri)
        assert key in shapes(p)
        rank = min(part[t] for t in tri)
        for e in tri:
            observed[e][key] += 1
            if rank == part[e]:
                tail[e][key] += 1
    for e,r in part.items():
        if r == 0:
            assert observed[e] == arm
        if not full:
            if r == 1:
                assert tail[e] == left and observed[e] == arm
            if r == 2:
                assert observed[e] == bridge
        elif r == 3:
            for s in pair:
                assert observed[e][s] >= (p*(p-1)//2)*pair[s]
        if full:
            for s in shapes(p):
                assert tail[e][s] <= arm[s] <= observed[e][s], (p,r,s)
    return len(part)


def symbolic():
    checked = 0
    for p in range(3,9):
        n = 3*p+2
        q,h = sizes(p,n)
        top,left,bridge,pair = counts(p,q,h)
        all_s = shapes(p)
        for j in range(1,p):
            s = (1,1,j)
            rest = {t for t in all_s if sum(t) >= sum(s)}
            d = 2*p-sum(s)
            assert passes(rest) and top[s] >= (p*4**p)*n**d
            assert sum(top[t] for t in rest) <= pair[s] <= bridge[s]
            assert all(top[t] >= left[t] for t in rest)
            assert top[s]-left[s] >= p*2**p*n**(p-1)*h**(d-p+1)
            if j < p-1:
                assert top[s] >= (p*3**p)*(p*q)**d
            else:
                assert top[s] == q**(p-1)
            checked += 1
        for a,b in product(all_s,repeat=2):
            assert passes({a,b}) == any(t[1] == 1 and sum(t) == min(sum(a),sum(b))
                                        for t in (a,b))
    return checked


def projected(p, s, helpers):
    # K_{2,2,2}. Edits are always between the last two parts.
    vertices = list(product(range(3), range(2)))
    all_e = [frozenset((u,v)) for u,v in combinations(vertices,2) if u[0] != v[0]]
    table = lift(p,s,all_e)
    edits = [e for e in all_e if not any(x[0] == 0 for x in e)]
    permanent = set()
    if helpers:
        for e in edits:
            for x in table[e]:
                permanent.add((table[e]-{x}) | {('leaf',e,x)})
    for i in range(len(edits)+1):
        edges = set(all_e) - set(edits[i:])
        physical_edges = {table[t] for t in edges} | permanent
        expected = set()
        for a,b,c in combinations(edges,3):
            if len(a | b | c) == 3:
                expected.add(frozenset((table[a],table[b],table[c])))
        by_target = set()
        for tri in triangles(physical_edges):
            t = signature(*tri)
            if t == s:
                by_target.add(frozenset(tri))
            if not helpers:
                assert t == s
        assert by_target == expected
        # Recover the ordinary labels independently on the two domains.
        actual = labels(physical_edges,by_target)
        ordinary = labels(edges,[frozenset(tri) for tri in combinations(edges,3)
                                 if len(set().union(*tri)) == 3])
        assert all(actual[table[t]] == k for t,k in ordinary.items())
        if i < len(edits):
            f = table[edits[i]]
            assert all(any((f - {v}) <= e for e in physical_edges) == helpers for v in f)
            assert not any(all((f - {v}) | {w} in physical_edges for v in f)
                           for w in set().union(*physical_edges)-f)
    return len(edits)+1


def contacts():
    # Two local components share a single root. No triangle can span both.
    parts = [component(4,[0,i],2,2,i) for i in (1,2)]
    for tri in triangles(set().union(*parts)):
        assert any(all(e in part for e in tri) for part in parts)
    return sum(projected(p,s,h) for p in range(4,10)
               for s in shapes(p) if s[1] >= 2
               for h in ([False,True] if s[1]+s[2] == p else [False]))


def small_certificate():
    # A rank-four local copy can use q=2 and h=16 instead of the
    # very loose symbolic sizes. Test every passing filter. Each
    # protected pair is used by at most one original record.
    p,q,h = 4,2,16
    top,left,bridge,pair = counts(p,q,h)
    internal_bridge = bridge - pair
    edges = list(shapes(p))
    total = 0
    for mask in product((0,1), repeat=len(edges)):
        chosen = [s for s,bit in zip(edges,mask) if bit]
        if not chosen or not passes(chosen):
            continue
        def val(x):
            return sum(x[s] for s in chosen)
        # The connector and the left arm each have only one possible
        # other original root in this copy.
        gain_arm = val(contact(p,h))
        gain_connector = val(contact(p,q))
        assert 2 <= val(top) <= min(val(bridge),val(pair))
        assert val(left) + gain_arm <= val(top)
        assert val(internal_bridge) + gain_connector <= val(top)
        total += 1
    return total


def packed_cores():
    # Two independent vertices share the first part of one block.
    # Turn on all sixteen possible cross pairs with public/private tags.
    from math import prod
    p = 4
    groups = [list(range(4)), list(range(4,8))]
    candidates = {(i,j): frozenset([i,j,(i,j,0),(i,j,1)])
                  for i,j in product(*groups)}
    vertices = set().union(*candidates.values())
    colours = groups + [[(i,j,t) for i,j in candidates] for t in (0,1)]
    blocks = set()
    degree = {}
    for c,group in enumerate(colours):
        t = 2 if c < 2 else 1
        for l in range(0,len(group),t):
            parts = [group[l:l+t]] + [[(c,l,z,i) for i in range(t)] for z in range(p-1)]
            for e in product(*parts):
                blocks.add(frozenset(e))
                for x in e:
                    degree[x] = prod(len(a) for a in parts[1:])
    assert vertices <= degree.keys()
    for tri in triangles(blocks | set(candidates.values())):
        assert all(e in blocks for e in tri)
    state = blocks.copy()
    for e in candidates.values():
        state.add(e)
        assert labels(degree,state) == degree
    return len(candidates)



if __name__ == '__main__':
    print('Rank-four filters',small_certificate(), 'Core prefixes',packed_cores())
    print('Symbolic thresholds', symbolic(), flush=True)
    print('Physical records', physical(3,3,8,3,True) + physical(4,2,3,2)
          + physical(5,2,2,2), flush=True)
    print('Lifted snapshots',contacts())
    print('PASS. Contact filters, support order and graph simulation.')
