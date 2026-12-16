"""Re-peel actual typed triangles and independently compare semantic dependencies."""
from collections import Counter
from itertools import combinations_with_replacement, product
from random import Random

from peer_layers import Layers, Circuit, family, analyze, local, reconstruct
from check_cover_family import MATRIX, check_host, peel, evaluate
from total_quota import Total


def check(h):
    old = check_host(h)
    assert all(h.colors[x] != h.colors[y] for x,y,a in h.records)
    assert max(Counter(e[:2] for e in h.records).values()) == 2
    return old


def solve(h, present):
    if h.expand:
        return peel(h.rules,present,set(),True)
    return peel(h.rules,present,h.permanent | (set(h.edits.values()) & present),True)


def matrix(r, m, expand=False):
    h = Layers(r, expand)
    h.build(m)
    old = check(h)
    states = {}
    plan = analyze(r)
    for flags in product((0,1),repeat=len(h.edits)):
        on = frozenset(k for k,v in zip(h.edits,flags) if v)
        added = {h.edits[k] for k in on}
        live = solve(h,old|added)
        hit = {(i,j) for i,j in m if (0,i) in on and (1,j) in on}
        expect = {h.cells[i,j] for i,j in hit} | {h.ors[i] for i,j in hit}
        if hit:
            expect.add(h.output)
        assert live == h.permanent | added | expect
        states[on] = live
    steps = 0
    for on,post in states.items():
        for k in on:
            pre = states[on-{k}]
            if expand:
                x,peers = h.peers[k]
                now = old | {h.edits[j] for j in on}
                assert reconstruct(r,now,pre,x,peers[0],plan) == post
            if h.output not in pre:
                assert (h.output in post) == bool(post-pre-{h.edits[k]})
                steps += 1
    if expand:
        # Damage non-peer guard edges. Recompute the old solution without
        # contracted guards before using the supplied-table algorithm.
        rng = Random(3308)
        for key,(x,peers) in h.peers.items():
            for prob in (.001,.01,.04):
                before = {e for e in sorted(old) if e not in h.permanent or
                          {x,*peers}.intersection(e[:2]) or rng.random() >= prob}
                pre = solve(h,before)
                after = before | {h.edits[key]}
                post = solve(h,after)
                assert reconstruct(r,after,pre,x,peers[0],plan) == post
    return steps,len(h.records)


def circuit(r,dag,expand=False):
    h = Circuit(r,expand)
    h.feedback(dag)
    old = check(h)
    assert len(h.peers[0][1]) == r.p-1
    pre = solve(h,old)
    post = solve(h,h.records)
    assert pre == h.permanent
    assert (h.output in post) == evaluate(dag) == bool((post & old)-pre)
    return len(h.records)


def parity(bits):
    dag = [True,False]
    e,o = 0,1
    for bit in bits:
        j = len(dag)
        dag.extend([bit,not bit,('and',e,j+1),('and',o,j),
                    ('and',o,j+1),('and',e,j),('or',j+2,j+3),('or',j+4,j+5)])
        e,o = j+6,j+7
    assert evaluate(dag) == sum(bits)%2
    return dag


def census():
    count = 0
    for p in range(1,5):
        for q in range(p,10):
            for t in range(q+1,2*q+1):
                r = family(p,q,t)
                info,core,order = analyze(r)
                b = r.b
                assert core == set(range(b))
                assert order == [{b},{b+1},{b+2}]
                assert all(info[a] == (p,core) for a in core)
                assert all(info[a][0] == q for a in set(info)-core)
                assert all(i in r.r[a,u,v] for i in (r.index,r.index-1,r.index-2)
                           for a in core for u,v in product(r.u,repeat=2))
                assert p*(b-1)*b//2 < t <= p*b*(b+1)//2
                count += 1
    return count


def compare():
    # Brute-force all minimal bags, independent of equal-mask grouping.
    rng = Random(212)
    checked = 0
    for _ in range(150):
        table = {}
        for a in range(2):
            for u,v in combinations_with_replacement(range(2),2):
                mask = rng.randrange(7)
                table[a,u,v] = table[a,v,u] = {i for i in range(3) if mask >> i & 1}
        if not all(set.union(*(table[a,u,v] for u,v in product(range(2),repeat=2)))
                   == {0,1,2} for a in range(2)):
            continue
        r = Total(range(2), (1,2,1), rng.randrange(2,6),table)
        r.certify()
        for a in r.u:
            high = max(max(Counter(v).values()) for v in r.basis[a])
            used = {i for v in r.basis[a] for pair in v for i in pair}
            assert (high,used) == local(r,a)
            checked += 1
    return checked


if __name__ == '__main__':
    print('semantic analysis',census(),compare())
    for p,q in [(1,1),(1,2),(1,5),(2,5),(3,6),(2,11)]:
        r = family(p,q)
        print('first hit',p,q,matrix(r,MATRIX))
        for op,x,y in product(('and','or'), (False,True),(False,True)):
            circuit(r,[x,y,(op,0,1)])
    for bits in product((False,True),repeat=3):
        circuit(family(1,2),parity(bits))
    print('expanded matrix',matrix(family(1,2),MATRIX,True))
    print('expanded feedback',circuit(family(1,2),[True,True,('and',0,1)],True))
    print('expanded false',circuit(family(2,4),[False,False,('or',0,1)],True))
