"""Compare recomputation, the old-table tests, the forest and physical motifs."""
from collections import Counter, defaultdict
from itertools import product, permutations
from random import Random

from quota_flow import Quotas, Graph, Index, stars, peel, recover, global_bit, realize
from quota_flow import example


def twins(types, arcs, x):
    o,i = stars(types, arcs)
    return [y for y,b in enumerate(types) if x != y and types[x] == b
            and o[x] == o[y] and i[x] == i[y]]


def compare(r,types,old,u,v,x):
    now = old | {(u,v)}
    pre,post = (peel(r.k,types,a) for a in (old,now))
    peers = twins(types,now,x)
    y = peers[0] if peers else None
    t = len(peers)
    if t >= r.g:
        counts = Counter((a,types[b]) for a,b in old if b in pre)
        assert global_bit(r,types,pre,u,v,x,y,counts) == bool(post-pre)
    if t >= r.d:
        assert recover(r,types,now,pre,x,y) == post
    if t >= r.m:
        cache = Index(r,types,old)
        cache.insert(u,v,x,y)
        assert {a for a in range(len(types)) if cache.query(a)} == post
    return (t >= r.g,t >= r.d,t >= r.m)


def exhaustive():
    tests = Counter()
    pairs = [(0,2),(0,3),(1,2),(1,3)]
    for vals in product(range(3),repeat=4):
        r = Quotas([vals[:2],vals[2:]])
        for types in product((0,1),repeat=4):
            for flags in product(range(3),repeat=4):
                old = {pair[::1 if flag == 1 else -1]
                       for pair,flag in zip(pairs,flags) if flag}
                for pair,flag in zip(pairs,flags):
                    if flag:
                        continue
                    for u,v in (pair,pair[::-1]):
                        for x in pair:
                            tests[compare(r,types,old,u,v,x)] += 1
    return tests


def physical(h,active,mark,y):
    support = h.arcs | {e[:2] for e in h.edits.values()}
    # An oriented uniform hyperedge has one tail, one typed head, and
    # common zero-demand anchors. Neutral faces never pay any requirement.
    n = len(h.types)
    for rank in (3,4,6):
        anchors = frozenset(range(n,n+rank-2))
        records = {(anchors|{u,v},None) for u,v in support}
        records |= {(anchors|{u,v},u) for u,v in active}
        assert len(records) == len(support)+len(active)
        assert all(len(face)==rank for face,_ in records)
        assert all((face,None) in records for face,_ in records)
        if y is not None:
            def profile(x):
                return {(face-{x},tail==x,tail if tail != x else None)
                        for face,tail in records if x in face}
            assert profile(y) == profile(mark)
        live = set(range(n))|anchors
        while True:
            cnt = Counter((u,h.types[next(iter(face-anchors-{u}))])
                          for face,u in records if u is not None and face <= live)
            new = anchors|{u for u in live-anchors if all(
                cnt[u,b] >= need for b,need in enumerate(h.r.k[h.types[u]]))}
            if live == new:
                break
            live = new
        assert live-anchors == peel(h.r.k,h.types,active)
    for butterfly in (False,True):
        edges,ports,guards = realize(h,active,support,butterfly)
        def same(x):
            return {(u if v == x else v,a) for u,v,a in edges if x in (u,v)}
        if y is not None:
            assert same(mark) == same(y)
        def edge(x,y,a):
            return min(x,y),max(x,y),a
        n = len(ports)
        adj = defaultdict(set)
        for u,v,a in edges:
            if a == 'guard':
                adj[u].add(v)
                adj[v].add(u)
        for u,v,a in edges:
            if a == 'port':
                continue
            if butterfly:
                assert any(edge(x,z,'guard') in edges
                           for x in adj[u]-{v} for z in adj[v]-{u})
            else:
                assert adj[u] & adj[v]
        contacts = set()
        for u,v in product(range(n),repeat=2):
            if h.side[u] == h.side[v]:
                continue
            a = 'back' if h.side[u] else 'forward'
            e = edge(u,v,a)
            if e not in edges:
                continue
            witness = [ports[u],ports[v],e]
            if butterfly:
                witness.append(edge(n,n+1,'corner'))
            assert set(witness) <= edges
            assert set(Counter(x for w in witness for x in w[:2]).values()) == {2}
            contacts.add((u,v))
        assert contacts == active
        assert peel(h.r.k,h.types,contacts) == peel(h.r.k,h.types,active)


def exercise(h, order, predicate, check_lifts=False):
    active = h.arcs.copy()
    on = set()
    before = peel(h.r.k,h.types,active)
    assert before == h.perm
    for k in order:
        u,v,x = h.edits[k]
        compare(h.r,h.types,active,u,v,x)
        on.add(k)
        active.add((u,v))
        after = peel(h.r.k,h.types,active)
        assert len(twins(h.types,active,x)) >= h.r.k[h.types[u]][h.types[v]]-1
        predicate(on,after,before)
        if check_lifts:
            ys = twins(h.types,active,x)
            physical(h,active,x,ys[0] if ys else None)
        before = after


def lower():
    matrix = {(0,0),(0,1),(1,1)}
    histories = 0
    for q in range(1,5):
        for external in (False,True):
            r = Quotas([[0,1 if external else q,q if external else 0],[1,0,0],[0,0,0]])
            assert r.g == r.d == r.m == q
            h = Graph(r)
            root = h.feedback(matrix,external)
            def hit(on,live,old):
                yes = any((0,i) in on and (1,j) in on for i,j in matrix)
                assert (root in live) == yes
                if root not in old:
                    assert bool(live-old) == yes
            for i,order in enumerate(permutations(h.edits)):
                exercise(h,order,hit,i==0)
                histories += 1
        r = example(1,q,q+1,2*q+3)
        assert (r.g,r.d,r.m) == (1,q,q+1)
        h = Graph(r)
        outputs = h.query_matrix(3,4,5,matrix)
        def matches(on,live,old):
            for j,u in outputs.items():
                assert (u in live) == any((i,j) in matrix for i in on)
        exercise(h,[1,0],matches,True)
        for op,x,y in product(('and','or'),(0,1),(0,1)):
            h = Graph(r)
            z = h.circuit([bool(x),bool(y),(op,0,1)])
            def response(on,live,old):
                assert (z in live) == bool(x*y if op == 'and' else x+y)
                assert live-old
            exercise(h,[0],response,x==1 and y==0)
    return histories


def forest():
    # H reads up to a high quota of W. A new H->W edge must skip all
    # earlier children of W. Several successive activations reuse a parent.
    rng = Random(713)
    steps = 0
    for t in (1,2,3):
        for threshold in (2,4,9,30):
            r = Quotas([[0,threshold,0],[0,0,t],[0,0,0]])
            assert (r.g,r.d,r.m) == (0,0,t)
            types = [0,0,0]
            groups = {}
            for c in range(3):
                start = len(types)
                types += [1]*(t+12)
                groups[c] = list(range(start,len(types)))
            z = list(range(len(types),len(types)+t))
            types += [2]*t
            active = {(v,w) for group in groups.values() for v in group for w in z[:-1]}
            active |= {(v,z[-1]) for group in groups.values() for v in group[:t]}
            active |= {(u,v) for c,group in groups.items() for v in group for u in range(c+1)}
            idx = Index(r,types,active)
            def update(u,v,x,peer):
                nonlocal steps
                assert (u,v) not in active
                active.add((u,v))
                assert len(twins(types,active,x)) >= t and peer in twins(types,active,x)
                idx.insert(u,v,x,peer)
                assert peel(r.k,types,active) == {i for i in range(len(types)) if idx.query(i)}
                steps += 1
            parent = groups[0][0]
            for c,group in groups.items():
                if c:
                    update(c,parent,parent,group[0])
                pool = [parent]
                for j,i in enumerate(group[t:]):
                    peer = parent if j%3 == 0 else rng.choice(pool)
                    update(i,z[-1],i,peer)
                    pool.append(i)
    return steps


def multi():
    rng = Random(1746)
    episodes = Counter()
    for _ in range(500):
        # A small oriented bipartite graph blown up into several equal stars.
        n = rng.randrange(2,6)
        r = Quotas([[rng.choice((0,0,0,1,2)) for _ in range(n)] for _ in range(n)])
        types = []
        groups = []
        for i in range(8):
            a = rng.randrange(n)
            groups.append(list(range(len(types),len(types)+4)))
            types += [a]*4
        final = set()
        for i in range(4):
            for j in range(4,8):
                sign = rng.choice((-1,0,1))
                if sign:
                    final |= {(u,v)[::sign] for u in groups[i] for v in groups[j]}
        base = final.copy()
        steps = []
        for _ in range(10):
            candidates = []
            out,into = stars(types,base)
            for group in groups:
                for x in group:
                    same = [a for a in group if x != a and out[a] == out[x] and into[a] == into[x]]
                    if len(same) >= max(r.m,1) and (out[x] or into[x]):
                        candidates.append((x,same[0]))
            if not candidates:
                break
            x,y = rng.choice(candidates)
            u,v = rng.choice(sorted(z for z in base if x in z))
            base.remove((u,v))
            steps.append((u,v,x,y))
        idx = Index(r,types,base)
        for u,v,x,y in reversed(steps):
            assert y in twins(types,base|{(u,v)},x)
            compare(r,types,base,u,v,x)
            idx.insert(u,v,x,y)
            base.add((u,v))
            assert peel(r.k,types,base) == {i for i in range(len(types)) if idx.query(i)}
            episodes[r.m] += 1
    return episodes


def cut_examples():
    for g in range(1,5):
        for d in range(g,7):
            for m in range(d,9):
                r = example(g,d,m,19)
                assert (r.g,r.d,r.m,r.gp,r.dp) == (g,d,m,g,d)
    # A unary cycle with a high outgoing demand, and a path beyond it.
    r = Quotas([[1,3,0],[0,0,6],[0,0,0]])
    assert (r.g,r.d,r.m,r.gp,r.dp) == (3,6,6,0,0)
    assert r.classify(3) == ('NL','AC0','NL',True,False)
    # Both a branching and a linear cycle.
    r = Quotas([[2,0,0,0],[0,1,3,0],[0,0,0,6],[0,0,0,0]])
    assert (r.g,r.d,r.m,r.gp,r.dp) == (3,6,6,2,2)
    assert r.classify(2) == ('P','NL','NL',False,False)


if __name__ == '__main__':
    cut_examples()
    print('mixed histories',multi())
    print('feedback histories',lower())
    print('forest',forest())
    print('two-type census',exhaustive())
