"""Finite checks of the bounded-birth index and rank-preserving host."""

from collections import Counter
from itertools import product
from random import Random

from check_facet_rows import all_faces, maximal
from check_ridge_index import profile
from fork_host import host, lift
from fork_index import ForkIndex, bound, subsets


def replay(domain, base, p, steps, cap=None, load=None):
    states = []
    degree = Counter()
    graph = set(base)
    old = maximal(all_faces(domain, graph, p))
    for e in steps:
        degree.update(subsets(e, p-1))
        graph = graph | {e}
        new = maximal(all_faces(domain, graph, p))
        states.append((new-old, old-new))
        old = new
    k = cap or max(len(born) for born, _ in states)
    d = load or max(degree.values())
    index = ForkIndex(domain, base, p, k, d)
    for e, (born,lost) in zip(steps,states):
        found = index.insert(e)
        assert set(found) == born and len(found) == len(born)
        assert set(index.losses(e,found)) == lost
        assert all(sum(f <= c for f in index.log) <= bound(p,k,d) for c in found)
    return len(states)


def small():
    cases = Counter()
    for p in (2,3):
        dom = set(range(p+2))
        cells = list(subsets(dom,p))
        for mask in range(1 << len(cells)):
            base = {f for i,f in enumerate(cells) if mask >> i & 1}
            for e in set(cells)-base:
                for k in (2,3):
                    cases[k] += replay(dom,base,p,[e],k)
    rng = Random(9337)
    total = 0
    for p in (2,3,4,5):
        dom = set(range(p+3))
        cells = list(subsets(dom,p))
        for _ in range(70):
            rng.shuffle(cells)
            count = rng.randrange(2, len(cells))
            total += replay(dom,set(cells[count:]),p,cells[:count])
    return sum(cases.values()), total


def grids():
    count = 0
    for p, d in ((2,4),(3,2),(3,3),(4,2)):
        groups = [range(i*d,(i+1)*d) for i in range(p)]
        points = set(range(p*d))
        changes = list(map(frozenset,product(*groups)))
        base = set(subsets(points,p))-set(changes)
        assert len(changes) == d**p
        count += replay(points,base,p,changes,1,d)
    return count


def graph_links(edges, e):
    left, right = e
    nbr = lambda v: set().union(*(a for a in edges if v in a))-{v}
    domain = nbr(left) & nbr(right)
    pairs = {a for a in edges if a <= domain}
    faces = all_faces(domain,pairs,2)
    corners = maximal(faces)
    for c in corners:
        for end in e:
            original = (c | e)-{end}
            candidates = set.intersection(*(nbr(v) for v in original)) - e
            assert candidates
    return {c | e for c in corners}


def blocked():
    # Membership in every monotone profile test follows from the
    # componentwise certificates. Here verify actual active links.
    steps = 0
    for n in (1,2,3,4):
        for data in ([[1]*n for _ in range(n)],
                     [[int(i==j) for j in range(n)] for i in range(n)],
                     [[0]*n for _ in range(n)]):
            selected = [0] if not any(0 in row for row in data) else list(range(n))
            domain, edges, writes, probes, z, _ = host(data, first=True, second=n <= 2)
            ds = ForkIndex(domain,edges,2,3,1)
            events = [writes[i] for i in selected]+probes
            for step,e in enumerate(events):
                j = step-len(selected)
                hit = 0 if j<0 else sum(data[i][j] for i in selected)
                wanted = graph_links(edges,e)
                assert len(wanted) == 2+hit and all(z in c for c in wanted)
                born = ds.insert(e)
                assert set(born) == wanted and not ds.losses(e,born)
                edges = edges | {e}
                steps += 1
    return steps


def projected():
    # Check projection and every scalar label on small dense lifts.
    cases = 0
    domain = set(range(5))
    full = set(subsets(domain,2))
    for p in (3,4):
        for i in range(5):
            graph = {e for e in full if (sum(e)+i)%3 != 0}
            points, records, anchor = lift(domain, graph, p)
            before = all_faces(points,records,p)
            for e in full-graph:
                after = all_faces(points,records | {anchor | e},p)
                a = all_faces(domain,graph,2)
                b = all_faces(domain,graph | {e},2)
                assert maximal(after)-maximal(before) == {anchor|s for s in maximal(b)-maximal(a)}
                for original,lifted in ((a,before),(b,after)):
                    for r in range(1,5):
                        for t in range(r+1,6):
                            if r not in original or t not in original:
                                continue
                            lab = profile(lifted, r+p-2,t+p-2)
                            assert all(lab[anchor|f] == k
                                       for f,k in profile(original,r,t).items())
                for r in range(1,p-1):
                    for t in range(p, len(domain)+p):
                        assert profile(before,r,t) == profile(after,r,t)
                cases += 1
    return cases


def mode(edges, objects, r, threshold):
    # Directly peel a union of live witnesses, including joint tests.
    live = set(objects)
    while True:
        counts = Counter()
        for (size, members) in edges:
            if members <= live:
                counts.update((x,size-r) for x in members)
        new = {x for x in live if threshold(counts[x,1], counts[x,2])}
        if live == new:
            return new
        live = new


def frozen():
    # Static r-faces are kept by their private cliques when the baseline
    # passes. Peel the remaining system directly on the original vertices.
    checked = 0
    for matrix in ([[1]], [[1,0],[0,1]], [[1,1],[0,0]]):
        vertices, edges, writes, probes, _, _ = host(matrix, False, False, False)
        edits = set()
        previous = {}
        for e in writes+probes:
            edits.add(e)
            edges.add(e)
            faces = set()
            for pair in edits:
                nbr = lambda v: set().union(*(a for a in edges if v in a))-{v}
                pts = set.intersection(*(nbr(v) for v in pair))
                faces.add(pair)
                for k in range(1,5):
                    faces.update(pair | s for s in subsets(pts,k)
                                 if all(f in edges for f in subsets(s,2)))
            for r in (2,3,4):
                dynamic = {a for a in faces if len(a) == r}
                arms = [(len(s), set(subsets(s,r)) & dynamic) for s in faces
                        if r < len(s) <= r+2]
                for op in (min,max):
                    for q in range(1,18):
                        key = r,op,q
                        live = mode(arms,dynamic,r,lambda a,b: op(a,b)>=q)
                        old, kept = previous.get(key,(set(),set()))
                        assert live & old == kept
                        previous[key] = dynamic,live
                        checked += bool(old)
    return checked



def cone():
    # On every four-vertex graph compare the apex formula against
    # independent peeling, including all ranks with possible supports.
    count = 0
    domain = set(range(4))
    pairs = list(subsets(domain,2))
    for mask in range(64):
        graph = {e for i,e in enumerate(pairs) if mask >> i & 1}
        plain = all_faces(domain,graph,2)
        plus = all_faces(domain|{4},graph|{frozenset((i,4)) for i in domain},2)
        for r in range(1,5):
            arms = lambda z: [(t,set(subsets(w,r))) for t in (r+1,r+2)
                              for w in z.get(t,())]
            for op in (max,min):
                for q in range(1,5):
                    rule = lambda a,b: op(a,b)>=q
                    projected = mode(arms(plain),plain.get(r,()),r,
                                     lambda a,b: rule(a+1,a+b))
                    expected = projected | {(f-{v})|{4} for f in projected for v in f}
                    assert mode(arms(plus),plus.get(r,()),r,rule) == expected
                    count += 1
    return count


if __name__ == '__main__':
    print('Exhaustive inserts, random prefixes',small(),flush=True)
    print('Grid steps',grids(),flush=True)
    print('Two and three births',blocked(),flush=True)
    print('Protected dynamic layers',frozen(),flush=True)
    print('Apex comparisons',cone(),flush=True)
    print('Rank lifts',projected(),flush=True)
    print('PASS. Ridge capacity, masks, matrix links, cone and lift.')
