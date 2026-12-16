"""Physical graph tests for birth thresholds and enumeration on twin streams."""
from collections import Counter
from itertools import combinations, count, product
from random import Random

from check_bipartite import delta
from check_caps import labels, triangle_motifs
from check_clones import adj, maximal, mirror, undirected, vertices
from link_index import CliqueIndex, HeightIndex, LinkIndex, subsets

rng = Random(723)


def faces(V,ok):
    return {S for S in subsets(V) if ok(S) and not any(ok(S | {i}) for i in V-S)}


def trace(V,final,t,mode):
    # Reverse the update history by deleting from a star with enough peers.
    H = set(final)
    def tag(e,x):
        if mode=='signed':
            return final[e]
        if mode=='ordered':
            return final[e]==x
        return None
    history = []
    while H:
        star = {x:{(e-{x},tag(e,x)) for e in H if x in e} for x in V}
        choices = []
        for x in sorted(V):
            peers = [r for r in sorted(V) if r != x and star[x]==star[r]]
            if star[x] and len(peers)>=t:
                for e in sorted(H,key=sorted):
                    if x in e:
                        choices.append((e,x,peers[0]))
        if not choices:
            break
        e,x,r = rng.choice(choices)
        H.remove(e)
        history.append((e,x,r))
    return H,history[::-1]


def test(V,final,t,arity,mode):
    H,history = trace(V,final,t,mode)
    if not history:
        return Counter()

    def ok(S):
        if any(frozenset(row) not in H for row in combinations(S,arity)):
            return False
        if mode == 'signed':
            return all(sum(final[frozenset(e)] for e in combinations(T,2))%2==0
                       for T in combinations(S,3))
        if mode == 'ordered':
            return all(len({final[frozenset(e)] for e in combinations(T,2)})==2
                       for T in combinations(S,3))
        return True

    old = faces(V,ok)
    idx = HeightIndex(V,ok,arity,len(V))
    caps = []
    if t>=2:
        for q in (1,2,4):
            caps.append(LinkIndex(V,H,ok,q))
            if mode=='graph':
                caps.append(CliqueIndex(V,H,q))
    metrics = Counter()
    for e,x,r in history:
        H.add(e)
        new = faces(V,ok)
        target = {('+',S) for S in new-old} | {('-',S) for S in old-new}
        out = list(idx.joint(e,x,r))
        assert len(set(out))==len(out) and set(out)==target, (mode,history,out,target)
        for entry in caps:
            entry.advance(x,r)
            for key in H:
                got = entry.query(key)
                want = min(entry.cap+1,sum(key <= C for C in new))
                assert got == want, (mode,arity,entry.cap,V,H,e,key,got,want,history)
                metrics['queries'] += 1
        metrics['insertions'] += 1
        metrics['losses'] += len(old-new)
        metrics['births'] += len(new-old)
        old = new
    return metrics


def streams():
    metrics = Counter()
    for abits in range(1<<10):
        V = frozenset(range(5))
        G = {frozenset(e) for i,e in enumerate(combinations(sorted(V),2)) if abits>>i&1}
        metrics.update(test(V,G,1,2,'graph'))
        metrics.update(test(V,G,2,2,'graph'))
    for t,mode in product((1,2),('graph','signed','ordered','uniform')):
        for _ in range(45):
            arity = 3 if mode=='uniform' else 2
            V = frozenset(range(8))
            groups = [0]*(t+1)+list(range(1,8-t))
            # Equal type labels guarantee agreement of signs and orientations.
            patterns = {p:rng.choice((0,1)) for p in combinations(sorted(set(groups)),arity)
                        if rng.randrange(5)>0}
            G = {}
            for e in combinations(sorted(V),arity):
                p = tuple(groups[i] for i in e)
                if p in patterns:
                    G[frozenset(e)] = e[patterns[p]] if mode=='ordered' else patterns[p]
            metrics.update(test(V,G,t,arity,mode))
    print('PASS. Exhaustive initial five-point graphs and sampled typed streams',dict(metrics))


def column_host(n,M,q,seal=True):
    ids = count()
    h,spare = next(ids),next(ids)
    R,C = [[(next(ids),next(ids)) for _ in range(n)] for _ in range(2)]
    G = set()
    for A,B in combinations(R,2):
        G.update(product(A,B))
    for i,j in M:
        G.update(product(R[i],C[j]))
    G.update((h,g[0]) for g in R+C)
    if q == 1 or not seal:
        extra = [next(ids) for _ in range(q-1)]
        G.update(product(extra,[h]+sum(map(list,C),[])))
        G.update((spare,v) for g in R+C for v in g)
        return undirected(G),h,R+C,None
    # In the h-neighbourhood, a complete bipartite block and q-1 cliques
    # keep all spoke levels fixed. Only the columns see the cliques.
    k = 4*n+q+1
    W,Z = [[next(ids) for _ in range(k)] for _ in range(2)]
    extra = [next(ids) for _ in range(q-2)]
    F = [next(ids) for _ in range(k-len(extra))]
    G.update(combinations(F,2))
    G.update(product(W,Z+extra+sum(map(list,R),[])))
    G.update(product(F+extra,sum(map(list,C),[])))
    G.update(product([h],W+Z+F+extra))
    U = vertices(G)-{h}
    G.update(product([spare],U))
    U.add(spare)
    L = len(U)+1
    # Put U inside a single part retaining all original internal edges.
    for A in (sorted(U),[h]):
        parts = [A+[next(ids) for _ in range(L-len(A))]]
        parts.extend([next(ids) for _ in range(L)] for _ in range(2))
        for a,b in combinations(parts,2):
            G.update(product(a,b))
    return undirected(G),h,R+C,(k,L,U)


def columns():
    states = 0
    M = {(0,0),(1,0),(1,1)}
    for q in (1,2,3):
        G,h,groups,levels = column_host(2,M,q)
        for mask in range(16):
            E = G | {(h,B[1]) for i,B in enumerate(groups) if mask>>i & 1}
            N = adj(mirror(E))
            for i,(r,x) in enumerate(groups):
                if not mask>>i&1:
                    continue
                assert N[x]==N[r]
                if i>=2:
                    S = N[h] & N[x]
                    local = {e for e in E if set(e)<=S}
                    d = len(maximal(local,S))
                    a = sum((mask>>j)&1 for j,l in M if i==l+2)
                    assert d == (1<<a)+q-1
            if levels:
                k,L,U = levels
                assert set(labels(vertices(E),map(set,E)).values())=={2*L}
                table = labels(E,triangle_motifs(E))
                assert all(d==(k if h in e and set(e)&U else L) for e,d in table.items())
            states += 1
    print('PASS.',states,'ordinary column states, including full layer checks for budgets 2 and 3.')


def transfers():
    # Recover maximal sets in each column link from the actual records.
    M = {(0,0),(1,0),(1,1)}
    states = 0
    for q in (1,2):
        G,h,groups,_ = column_host(2,M,q,seal=False)
        V = vertices(G)
        for mode in ('mutual','rank3','rank4'):
            p = int(mode[-1]) if mode.startswith('rank') else 2
            tags = frozenset(range(-p+2,0))
            if tags:
                allowed = {S for S in map(frozenset,combinations(V|tags,p))
                           if not any(set(g)<=S for g in groups)}
            for mask in range(16):
                E = G | {(h,g[1]) for i,g in enumerate(groups) if mask>>i & 1}
                if tags:
                    records = {S for S in allowed if not tags<=S or tuple(sorted(S-tags)) in E}
                    def ok(T):
                        return all(frozenset(A) in records for A in combinations(T,p))
                else:
                    records = mirror(E) | {(g[1],h) for g in groups}
                    def ok(T):
                        return all((a,b) in records for a in T for b in T if a!=b)
                for i,(r,x) in enumerate(groups):
                    if not mask>>i & 1:
                        continue
                    seed = tags | {h,x}
                    if tags:
                        assert {A-{x} for A in records if x in A} == {A-{r} for A in records if r in A}
                        before = {S for S in allowed if not tags<=S or tuple(sorted(S-tags)) in E-{(h,x)}}
                        assert records-before == {seed}
                    else:
                        for arcs in (records,{(b,a) for a,b in records}):
                            N = adj(arcs)
                            assert N[x]==N[r]
                        before = mirror(E-{(h,x)}) | {(g[1],h) for g in groups}
                        assert records-before == {(h,x)}
                    if i>=2:
                        link = frozenset(a for a in V-seed if ok(seed | {a}))
                        D = len(faces(link,lambda S: ok(seed | S)))
                        hit = any((mask>>j)&1 for j,l in M if i==l+2)
                        assert (D>q)==hit
                    states += 1
    print('PASS.',states,'physical mutual-arc and rank-three/four single-record transfers.')



def rectangles():
    states = 0
    M = {(0,0),(1,0),(1,1)}
    for q,t in product((1,2,3,4),(1,2,4)):
        ids = count()
        T = [next(ids) for _ in range(q)]
        Y = [next(ids),next(ids)]
        R,C = [[[next(ids) for _ in range(t+1)] for _ in range(2)] for _ in range(2)]
        E = set()
        for i in range(2):
            E.update(product(R[i],T))
            E.update(product(C[i],T+[Y[i]]))
            for b in range(1,q):
                E.update(product([next(ids)],T[:b]+[Y[i]]))
        for i,j in M:
            E.update(product(R[i],[Y[j]]))
        for mask in range(16):
            G = E-{(R[i][0],T[0]) for i in range(2) if mask>>i & 1}
            G -= {(C[i][0],Y[i]) for i in range(2) if not (mask>>(2+i))&1}
            N = adj(G)
            for i in range(2):
                if not mask>>i&1:
                    assert all(N[x]==N[R[i][0]] for x in R[i])
                if mask>>(2+i)&1:
                    assert all(N[x]==N[C[i][0]] for x in C[i])
                    hit = any((mask>>j)&1 for j,l in M if l==i)
                    assert (delta(G,(C[i][0],Y[i]))[0]>q)==hit
            states += 1
    print('PASS.',states,'closed-rectangle states with up to four peers.')


def collapse():
    # All three clones can complete the fixed seed. Initially the marked
    # one cannot take both additional points. Its two choices coalesce.
    V = frozenset(range(8))
    seed = frozenset((3,4,5))
    e = frozenset((0,6,7))
    H = {S for S in map(frozenset,combinations(V,3)) if len(S & {0,1,2})<=1}
    H.remove(e)
    def ok(S):
        return all(frozenset(row) in H for row in combinations(S,3))
    idx = LinkIndex(V,H,ok,3)
    assert idx.query(seed)==4
    H.add(e)
    idx.advance(0,1)
    assert idx.query(seed)==3
    assert len([C for C in faces(V,ok) if seed<=C])==3
    # Test the overflow certificate on a graph with many singleton rows.
    V = frozenset(range(16))
    E = {frozenset((0,1))} | {frozenset((a,b)) for a in (0,1) for b in range(2,16)}
    ok = lambda S: all(frozenset(row) in E for row in combinations(S,2))
    idx = LinkIndex(V,E,ok,1)
    key = frozenset((0,1))
    assert idx.tables[key] is None and idx.query(key)==2
    print('PASS. Rank-three coalescence and the closed-row overflow certificate.')


def heavy():
    from triangle_flag import TriangleFlag
    cases = 0
    for n in (40,100,200):
        E = list(combinations(range(n),2))
        for init in (0,n//2,3*n):
            rng.shuffle(E)
            stream = list(dict.fromkeys([(min(x,y),max(x,y)) for x in range(5)
                                        for y in range(n) if x!=y] + E[:2*n]))
            rng.shuffle(stream)
            idx = TriangleFlag(n,len(stream),stream[:init])
            N = adj(mirror(set(stream[:init])))
            for a,b in stream[init:]:
                assert idx.insert_count(a,b)==len(N[a] & N[b])
                N[a].add(b)
                N[b].add(a)
                cases += 1
    print('PASS.',cases,'common-neighbour queries including heavy-vertex promotions.')



if __name__=='__main__':
    collapse()
    heavy()
    streams()
    rectangles()
    transfers()
    columns()
