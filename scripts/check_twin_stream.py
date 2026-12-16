"""Compare the indices, matrix hosts and independent switches with fresh peeling."""
from collections import Counter
from itertools import combinations, count, permutations, product
from random import Random

from bipartite_gates import incidence, ladder
from check_bipartite import core, delta
from check_caps import labels, butterflies, triangle_motifs
from check_clones import adj, directed, mirror, undirected, vertices
from check_pins import intersection_motifs
from check_time_events import tiles, wiring
from twin_stream import (CopyIndex, IntersectionIndex, PairIndex, WingIndex,
                         pattern, rooted, survivors)

rng = Random(386)


def wings():
    seen = Counter()
    for k, strong in product((2,3,4), (False,True)):
        t = k-1+strong
        rows, cols = range(t+3), range(10,13+t)
        domain = set(product(rows, cols))
        for _ in range(120):
            G = {e for e in domain if rng.randrange(6) < 2}
            # Generate the stream backward, so every insertion is legal.
            G |= set(product(range(t+1), rng.sample(list(cols), rng.randint(1,3))))
            if _ % 3 == 0:
                G = set(product(rows, rng.sample(list(cols),rng.randint(1,len(cols)))))
            trace = []
            while G:
                N = adj(mirror(G))
                choices = []
                for a, b in G:
                    for x in (a,b):
                        twins = [i for i in N if x != i and N[i] == N[x]]
                        if len(twins) >= t:
                            choices.append(((a,b), x, twins[0]))
                if not choices:
                    break
                e, x, r = rng.choice(choices)
                trace.append((e,x,r))
                G.remove(e)
            index = WingIndex(G,k,strong)
            for e,x,r in reversed(trace):
                before = set(index.live)
                G.add(e)
                after = survivors(G,butterflies,k)
                flag = index.insert(e,x,r)
                assert flag == bool((after-before)-{e}) and after == index.live
                seen[strong,flag] += 1
                fresh = PairIndex(index.N,k+strong)
                assert fresh.count == index.pairs.count and fresh.tracker == index.pairs.tracker
                if not strong:
                    rep = index.rep
                    for i,j in domain:
                        assert ((rep.get(i,i),rep.get(j,j)) in index.bad) == pattern(index.N,after,i,j)
    assert len(seen) == 4
    print('PASS. Bitruss steps by (strong, promotion)', dict(seen))


def hyper_cache():
    seen = Counter()
    for k, strong in product((2,3,4), (False,True)):
        t = k+strong
        for _ in range(60):
            G = set()
            trace = []
            for j in range(2):
                group = list(range(j*10,j*10+t+1))
                rem = rng.sample(list(combinations(range(20,26),2)),rng.randint(1,5))
                G.update(frozenset((x,*a)) for x,a in product(group,rem))
                e = frozenset((group[0],*rem[0]))
                trace.append((e,group[0],group[1]))
                G.remove(e)
            G.update(frozenset(a) for a in rng.sample(list(combinations(range(20,26),3)),3))
            index = IntersectionIndex(G,k)
            lazy = CopyIndex(index.live.copy())
            for e,x,r in trace:
                old = set(index.live)
                G.add(e)
                after = survivors(G,intersection_motifs,k)
                flag = index.insert(e,x,r)
                assert after == index.live and flag == bool((after-old)-{e})
                seen[strong,flag] += 1
                actual = set(rooted(G,after))
                for a in G:
                    for i in a:
                        assert ((index.rep.get(i,i), index.key(a)) in index.bad) == ((i,a) in actual)
                if strong:
                    lazy.insert(x,r)
                    assert all(lazy.contains(a) == (a in after) for a in G)
    # At k=2 two old partners may occupy both spare points. The common
    # root 5 is outside their class. Test each role as the inserted record.
    H = {frozenset((i,5,*p)) for i in range(3) for p in [(6,7),(6,8),(7,9)]}
    for e in H:
        if 0 not in e:
            continue
        index = IntersectionIndex(H-{e},2)
        assert not index.insert(e,0,1)
        assert not index.live
        assert all((index.rep[i],index.key(a)) in index.bad for a in H for i in a if i==5)
    assert len(seen) == 4
    print('PASS. Intersection steps by (strong, promotion)', dict(seen))


def host(k, M, probe):
    # Vertices are numbered separately, the shore map determines orientation.
    ids, shore, groups, edges = count(), {}, [], set()

    def fresh(i,n=1):
        block = [next(ids) for _ in range(n)]
        shore.update(dict.fromkeys(block,i))
        return block

    def fill(A,B,C):
        for left,right in ((A,B),(B,C),(C,A)):
            edges.update(product(left,right))

    R = {i:fresh(0,k) for i in sorted({i for i,j in M})}
    C = {j:fresh(1,k) for j in sorted({j for i,j in M})}
    h, = fresh(2)
    groups.extend([*R.values(),*C.values()])
    for i,j in M:
        fill(R[i],C[j],fresh(2,k-1))
    edits = []
    for i,A in R.items():
        edges.update(product([h],A[1:]))
        edits.append((i,(h,A[0])))
    for j,A in C.items():
        edges.update(product(A[1:],[h]))
        edits.append((2+j,(A[0],h)))
    read = None
    if probe:
        p, = fresh(1)
        read = p,h
        edges.add(read)
        for A in R.values():
            fill(A,[p,*fresh(1,k-1)],fresh(2,k))
        for a in fresh(0,k-1):
            fill([a,*fresh(0,k-1)],fresh(1,k),[h,*fresh(2,k-1)])
            fill([a,*fresh(0,k-1)],[p,*fresh(1,k-1)],fresh(2,k))
    sinks = fresh(3,k)
    aux = set()
    other = vertices(edges) - set().union(*groups)
    for g in groups+[[v] for v in other]:
        private = fresh(4,k+2)
        aux.update(product(g,sinks))
        aux.update(permutations(private,2))
        aux.update(mirror(set(product(private,g+sinks))))
    def lift(e):
        return frozenset((*e,-1-shore[e[0]]))
    return edges, edits, read, aux, lift, groups


def matrix():
    M = {(0,0),(0,1),(1,0)}
    for k,probe in product((2,3,4),(False,True)):
        base, edits, read, aux, lift, groups = host(k,M,probe)
        initial = labels(undirected(base),triangle_motifs(undirected(base)))
        for mask in range(16):
            yes = any((mask >> i)&1 and (mask >> (j+2))&1 for i,j in M)
            G = base | {e for i,e in edits if (mask >> i)&1}
            for i,e in edits:
                if mask >> i & 1:
                    group, = [g for g in groups if g[0] in e]
                    for A in (G|aux,{(v,u) for u,v in G|aux}):
                        N = adj(A)
                        assert all(N[v] == N[group[0]] for v in group)
            E = undirected(G)
            levels = labels(E,triangle_motifs(E))
            assert bool({e for e in initial if levels[e] != initial[e]}) == yes
            assert set(levels.values()) <= {k-1,k}
            if not yes:
                assert all(levels[e] == k-1 for e in E-initial.keys())
            if read:
                assert (levels[tuple(sorted(read))] == k) == yes
            H = {lift(e) for e in G}
            high = labels(H,intersection_motifs(H))
            assert all(high[lift(e)] == levels[tuple(sorted(e))] for e in G)
            for c,f in ((k,k),(k+1,0),(0,k+1),(k-1,k)):
                live = directed(G|aux,c,f)
                assert live & G == {e for e in G if levels[tuple(sorted(e))] >= c and f <= k}
                if max(c,f) <= k:
                    assert aux <= live
    print('PASS. 96 matrix states, all undirected and intersection levels, four directed slices.')


def flag_switches(asks, switches, k):
    # One extra private hole per switch. Seven rim edges are unconditional.
    tasks = [a+[[]] if i in switches else a for i,a in enumerate(asks)]
    rims = {}
    graph, _, probes, _ = tiles(tasks, rims=rims)
    edges = set(graph)
    ids = count(max(vertices(edges))+1)
    hubs = [next(ids) for _ in range(k-2)]
    permanent = set(product(vertices(edges),hubs))
    control = []
    for i in switches:
        T, *other = sorted(rims[i,len(asks[i])])
        permanent.update(other)
        control.append(T)
    for u,v in sorted(permanent):
        edges.update(combinations(sorted([u,v]+[next(ids) for _ in range(k)]),2))
    real = {e:frozenset((*e,next(ids))) for e in sorted(edges)}
    H = set(real.values())
    keys = []
    for T in control:
        l = T[0]
        a, = real[T]-set(T)
        v,g,c,d = (next(ids) for _ in range(4))
        H.add(frozenset((l,v,g)))
        for j in range(k+1):
            i = next(ids)
            A = frozenset((i,a,c))
            H.update((A,frozenset((i,a,v)),frozenset((i,c,d))))
            if not j:
                keys.append(A)
    return H,keys,real[probes[0]]


def core_switches(asks, switches, k, strong):
    G,keys,marks,logic = incidence(asks,switches,k,k)
    ids = count(max(vertices(G))+1)
    cols = adj({(c,r) for r,c in G})
    edits = []
    for a,z in keys:
        u, = cols[z] & logic
        s = next(ids)
        if strong:
            pivot = next(ids)
            G.remove((a,z))
            G.add((pivot,z))
        else:
            pivot = u
            pad = {c for c,R in cols.items() if len(R) == k and R & logic == {u}}
            assert len(pad) == k-1 and z in pad
            G = {(i,j) for i,j in G if j not in pad}
            G.add((s,next(c for c,R in cols.items() if len(R)==k and not R & logic)))
        hubs = [next(ids) for _ in range(k-1+strong)]
        G.update(product([s,pivot,*(cols[z]-{a,u})],hubs))
        edits.append((s,hubs[0]))
    return G, edits, marks[0]


def wing_switches(asks, switches, k, strong):
    def board(b,k):
        x,y,v,c,w,d = b.fresh(6)
        b.block([x,*b.fresh(k-2+strong)],[y,c,w,d])
        b.block(b.fresh(k),[c,w,d])
        b.block(b.fresh(k+1),[y,w])
        b.block([v],[y,c])
        if not strong:
            b.solid((v,c),k)
        return (x,y),(v,y)
    G,keys,marks,_ = ladder(asks,switches,k,make_switch=board)
    assert all(delta(G,e)[0]==4 for e in keys)
    return G,keys,marks[0]


def switches():
    total = 0
    for M in (set(),{(0,0)}):
        size,arcs,keys = wiring(1,M)
        asks = [[[]] for _ in range(size)]
        for x,y in sorted(arcs)+keys:
            asks[x][0].append(len(asks))
            asks.append([[y]])
        toggles = range(len(asks)-len(keys),len(asks))
        for k in (2,3):
            H,L,p = flag_switches(asks,toggles,k)
            tests = [(H,L,p,intersection_motifs,True)]
            for strong in (True,False):
                tests.append((*wing_switches(asks,toggles,k,strong),butterflies,strong))
                if k>=3:
                    tests.append((*core_switches(asks,toggles,k,strong),None,strong))
            for G,E,probe,motifs,strong in tests:
                if motifs:
                    witnesses = list(motifs(G))
                for mask in range(8):
                    yes = bool(M) and mask == 7
                    off = {e for i,e in enumerate(E) if not (mask>>i)&1}
                    F = G-off
                    if motifs:
                        live = {e for e,h in labels(F,(f for f in witnesses if not f & off)).items() if h>=k}
                    else:
                        live = set.union(*core(F,k,k))
                    if not mask:
                        initial = live
                    assert (probe in live) == yes
                    if not strong:
                        assert bool((live-initial)-set(E)) == yes
                    total += 1
    print('PASS.', total, 'independent gate states including the support-two intersection probe.')


def clique_host(n, M, t):
    # Six complete tripartite blocks protect the incidences between
    # the three original shores and the three sets of common neighbours.
    ids = count()

    def fresh(size):
        return [next(ids) for _ in range(size)]

    h, = fresh(1)
    R,C = [[fresh(t+1) for _ in range(n)] for _ in range(2)]
    D,F = [[fresh(t) for _ in range(n)] for _ in range(2)]
    A,Z = [sum(groups,[]) for groups in (R+D,C+F)]
    k = len(A)+1
    E = set()
    for i,j in product(range(n),repeat=2):
        if (i,j) in M:
            E.update(product(R[i],C[j]))
        else:
            E.update(product(R[i],F[j]))
            E.update(product(D[i],C[j]))
    E.update(product([h],set(A+Z)-{g[0] for g in R+C}))
    for L,T in combinations(([h],A,Z),2):
        P = fresh(k)
        for side in (L,T):
            parts = [side+fresh(k-len(side)),P,fresh(k)]
            for left,right in combinations(parts,2):
                E.update(product(left,right))
    return undirected(E), k, h, R+C


def births():
    cases = 0
    for M,t in product((set(),{(0,0),(1,0),(1,1)},set(product(range(2),repeat=2))),(1,2)):
        base,k,h,groups = clique_host(2,M,t)
        for mask in range(16):
            G = base | {(h,g[0]) for i,g in enumerate(groups) if mask >> i & 1}
            N = adj(mirror(G))
            assert set(labels(vertices(G),map(set,G)).values()) == {2*k}
            tri = list(triangle_motifs(G))
            assert set(labels(G,tri).values()) == {k}
            assert all(not set.intersection(*(N[x] for x in vertices(f))) for f in tri)
            for i,g in enumerate(groups):
                if not mask >> i & 1:
                    continue
                assert all(N[g[0]] == N[r] for r in g)
                extra = sum(bool(mask >> (j+2) & 1) for a,j in M if i==a) if i<2 else (
                        sum(bool(mask >> a & 1) for a,j in M if j==i-2))
                assert len(N[h] & N[g[0]]) == k+2*t+extra
            cases += 1
    print('PASS.',cases,'birth threshold states with every Core and Truss level frozen.')



def local():
    # All neighbourhood graphs up to five vertices, including extra triangles.
    cases = 0
    for bits in range(1024):
        H = {e for i,e in enumerate(combinations(range(5),2)) if bits>>i & 1}
        S = {v for v,d in labels(range(5),map(set,H)).items() if d>=2}
        G = H | set(product((-2,-1),range(5)))
        low = survivors(G-{(-2,0)},triangle_motifs,2)
        high = survivors(G,triangle_motifs,2)
        assert S == {v for i,v in high if i==-2}
        pred = 0 in S and any((0,w) in H and {(-2,w),(0,w)}-low for w in S)
        assert pred == bool(high-low-{(-2,0)})
        cases += 1
    print('PASS.',cases,'neighbourhoods for the support-two global test.')


if __name__ == '__main__':
    wings()
    hyper_cache()
    matrix()
    births()
    switches()
    local()
