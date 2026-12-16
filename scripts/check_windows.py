"""Deterministic checks of count and parity reductions, including promises."""

from collections import Counter
from itertools import product
from random import Random

from check_facet_rows import all_faces, maximal
from check_fork import mode
from fork_host import host
from fork_index import subsets
from section_index import section
from window_index import WindowIndex, code, project, separate


def powerset(s):
    return [a for k in range(len(s)+1) for a in subsets(sorted(s),k)]


def truth(v, a, e, p):
    return {x for x in maximal(all_faces(v,a,p)) if e <= x}


def orders(born,e,depth):
    return frozenset(t for t in section(born,e,depth) if len(t)>=2)


def prepare(v,base,alphabet,p,k):
    # All candidate prefixes of the public alphabet, independent of edit order.
    rows = {e:set() for e in alphabet}
    for e in alphabet:
        for z in powerset(alphabet-{e}):
            b = truth(v,base | z | {e},e,p)
            if len(b)<=k:
                rows[e].add(orders(b,e,min(p,k-1)))
    last = {e:{frozenset(t for t in r if len(t)==min(k-1,p))
               for r in family} for e,family in rows.items()}
    return code(v,rows),code(v,last)


def histories():
    rng = Random(17361)
    n = Counter()
    for p in (2,3,4):
        v = frozenset(range(p+4))
        tests = powerset(v)
        cells = list(subsets(v,p))
        for _ in range(12):
            rng.shuffle(cells)
            alphabet = set(cells[:4])
            base = set(cells[4:rng.randint(5,len(cells))]) if _%2 else set(cells[4:])
            seq = sorted(alphabet,key=sorted)
            rng.shuffle(seq)
            load = Counter(r for e in seq for r in subsets(e,p-1))
            before = set(base)
            cap = 0
            for e in seq:
                before.add(e)
                cap = max(cap,len(truth(v,before,e,p)))
            for k in {cap,max(cap,p+1)}:
                ds = WindowIndex(v,base,p,k,max(load.values()))
                (masks,table),(final,lookup) = prepare(v,base,alphabet,p,k)
                n['parity tests'] += len(masks)
                copies = {w:{f for f in base if f<=w} for w in tests}
                for e in seq:
                    ds.start(e)
                    born = truth(v,ds.now,e,p)
                    assert len(born)<=k
                    answers = {}
                    for w in tests:
                        if not e <= w:
                            continue
                        copies[w].add(e)
                        b = truth(w,copies[w],e,p)
                        assert project(born,w)==b and len(b)<=len(born)
                        answers[w] = b
                        n['projections'] += 1
                    counts = [len(answers.get(w,())) for w in tests]
                    s,out = ds.from_counts(e,tests,counts)
                    assert len(out)==len(born) and set(out)==born
                    n['small certificates'] += len(s)<len(v)
                    reply = tuple(len(orders(answers.get(w,()),e,min(p,k-1)))%2
                                  for w in masks)
                    recovered = table[e,reply]
                    assert recovered == orders(born,e,min(p,k-1))
                    out = ds.from_row(e,recovered)
                    assert len(out)==len(born) and set(out)==born
                    if 3<=k<=p+1:
                        out = ds.from_threshold(e,tests,[c==k for c in counts])
                        assert len(out)==len(born) and set(out)==born
                        n['threshold'] += 1
                        n['threshold met'] += len(born)==k
                    if k>=3:
                        last = tuple(sum(len(t)==min(p,k-1) for t in
                                         orders(answers.get(w,()),e,p))%2 for w in final)
                        out = ds.from_last_order(e,lookup[e,last])
                        assert len(out)==len(born) and set(out)==born
                        n['last order'] += 1
                    n['steps'] += 1
    return n


def false_certificate():
    # No older insertions. The whole set is the only test needed when
    # no hidden record can be excluded. S=E itself loses a facet.
    v = set(range(6))
    e = frozenset({0,1})
    base = {frozenset({i,j}) for i in e for j in v-e}
    ds = WindowIndex(v,base,2,4,1)
    ds.start(e)
    s,out = ds.from_counts(e,[v],[4])
    assert s==e and len(project(out,s))==1 and set(out)==truth(v,ds.now,e,2)


def designs():
    v = set(range(9))
    cases = [(a,b) for a in subsets(v,3) for b in subsets(v-a,2)]
    tests = separate(v,cases)
    assert all(any(a<=w and not b&w for w in tests) for a,b in cases)
    return len(cases),len(tests)


def cone_shadows():
    checks = 0
    pairs = list(subsets(range(4),2))
    for bits in range(64):
        edges = {a for i,a in enumerate(pairs) if bits>>i&1}
        for apex in (4,5):
            plain = all_faces(set(range(apex)),edges,2)
            edges.update(frozenset({apex,v}) for v in range(apex))
            added = all_faces(set(range(apex+1)),edges,2)
            for r in range(1,apex+2):
                arms = lambda graph: [(t,set(subsets(f,r))) for t in (r+1,r+2)
                                      for f in graph.get(t,())]
                for op,q in product((min,max),(1,2,4)):
                    live = mode(arms(plain),plain.get(r,()),r,lambda a,b: op(a+1,b+a)>=q)
                    result = mode(arms(added),added.get(r,()),r,lambda a,b: op(a,b)>=q)
                    got = {s for f in result for s in powerset(f)}
                    want = {s for f in live for s in powerset(f|{apex}) if len(s)<=r}
                    assert got==want
                    checks += 1
    return checks


def parity_hosts():
    checks = 0
    for m in product((0,1),repeat=4):
        v,base,writes,probes,_,_ = host([m[:2],m[2:]],False,False,False)
        for t in range(2,7):
            apex = set(range(len(v),len(v)+t-2))
            current = base | {f for f in subsets(v|apex,2) if f&apex}
            for i,f in enumerate(writes):
                prior = set()
                for j,e in enumerate(probes):
                    def extensions(records):
                        pool = {x for x in (v|apex)-e if
                                all(frozenset({z,x}) in records for z in e)}
                        # Any newly feasible external clique must contain f.
                        return {s for k in range(2,t+2) for s in subsets(pool,k)
                                if f<=s and all(a in records for a in subsets(s,2))}
                    assert not extensions(current|prior)
                    extra = extensions(current|prior|{f})
                    want = {f|a for a in powerset(apex)} if m[2*i+j] else set()
                    assert extra==want
                    assert sum(len(a)==t for a in extra)==m[2*i+j]
                    prior.add(e)
                    checks += 1
    return checks


def parallel():
    from math import comb
    cases = 0
    for sel in range(1,1<<9):
        orders = [i+1 for i in range(9) if sel>>i&1]
        stride = 1 << (max(orders).bit_length()-1)
        offset = min(i for i in orders if i>=stride)-stride
        parity = lambda n: sum(comb(n,i) for i in orders)%2
        for m in range(18):
            assert parity(offset+stride*m) ^ parity(offset) == m%2
            cases += 1
    # Two old cliques and the new one have the same size. Check every
    # rank with the first two positive extension coordinates.
    ranks = 0
    v = set(range(9))
    e = frozenset({0,2})
    for q in range(6):
        common = set(range(4,4+q))
        edges = set(subsets(common|{0,1},2)) | set(subsets(common|{2,3},2))
        a = all_faces(v,edges,2)
        b = all_faces(v,edges|{e},2)
        assert maximal(a) <= maximal(b)
        assert maximal(b)-maximal(a)=={e|common}
        for r in range(1,q+3):
            arms = lambda graph: [(t,set(subsets(s,r))) for t in (r+1,r+2)
                                  for s in graph.get(t,())]
            for op,k in product((min,max),(1,2,3,6,9,14)):
                keep = lambda x,y: op(x,y)>=k
                old = mode(arms(a),a[r],r,keep)
                new = mode(arms(b),b[r],r,keep)
                assert new & a[r]==old
                ranks += 1
    return cases,ranks


def bipartite():
    from math import comb
    from check_caps import butterflies
    from check_bipartite import delta
    x,y = set(range(3)),set(range(3,6))
    fixed = set(subsets(x,2)) | set(subsets(y,2))
    checked = 0
    for i,j in product(x,y):
        e = frozenset({i,j})
        for before in powerset(set(product(x,y))-{(i,j)}):
            after = before | {(i,j)}
            records = fixed | {frozenset(a) for a in after}
            got = truth(x|y,records,e,2)
            assert len(got)==delta(after,(i,j))[0]
            raw = len(orders(got,e,2))
            same = comb(sum(a==i for a,b in before),2)+comb(sum(b==j for a,b in before),2)
            assert raw == same+sum((i,j) in g for g in butterflies(after))
            checked += 1
    return checked


def boundaries():
    # Inducing on the bridge endpoints loses both old singletons.
    v = set(range(6))
    e = frozenset({0,3})
    edges = set(subsets(range(3),2)) | set(subsets(range(3,6),2))
    for w in (v,e):
        before = {f for f in edges if f<=w}
        a,b = (all_faces(w,t,2) for t in (before,before|{e}))
        assert len(maximal(a)-maximal(b)) == (2 if w==e else 0)
        def core(faces):
            return mode([(2,set(subsets(f,1))) for f in faces[2]],faces[1],1,
                        lambda a,b:a>=1)
        assert (core(a)==core(b)) == (w==v)


if __name__ == '__main__':
    false_certificate()
    boundaries()
    print('Histories',histories(),flush=True)
    print('Design cases and masks',designs(),flush=True)
    print('Iterated cone shadows',cone_shadows(),flush=True)
    print('Parallel masks and frozen ranks',parallel(),flush=True)
    print('Biclique and butterfly comparisons',bipartite(),flush=True)
    print('Parity hosts',parity_hosts(),flush=True)
    print('PASS. Induced counts, unweighted parity and promise boundaries.')
