"""Finite checks for the graph reduction, frozen codes and rectangle loads."""

from collections import Counter
from random import Random

from check_facet_rows import all_faces, maximal
from couple_host import build, code, predicted
from couple_index import Buckets, MatchingIndex, CoupleIndex, graph
from fork_index import subsets


def run(base,domain,p,seq):
    cur = set(base)
    expected = []
    load = Counter()
    for e in seq:
        load.update(subsets(e,p-1))
        cur.add(e)
        expected.append({a for a in maximal(all_faces(domain,cur,p)) if e <= a})
    d = max(load.values())
    ds = CoupleIndex(domain,base,p,max(map(len,expected)),d)
    # The test builds the fixed graph for the entire missing alphabet,
    # never only for pairs known to be consecutive or queried.
    alphabet = set(subsets(domain,p))-base
    fixed = graph(base,p,alphabet,range(1,p+1))
    buckets = Buckets(alphabet,fixed)
    cases = Counter()
    for e,born in zip(seq,expected):
        ds.start(e)
        neighbors = buckets.ask(e)
        assert len(neighbors) == len(set(neighbors))
        assert set(neighbors) == fixed[e] & set(ds.log[:-1])
        target = ds.listed_edits(e,born)
        wanted = {f for f in ds.log[:-1] if ds.ok(e | f)}
        assert target == wanted
        if d == 1 and p <= 3:
            assert set(neighbors) == target
        if d == 1:
            assert ds.recover_mask(e,neighbors,True) == target
        assert ds.recover_mask(e,neighbors) == target
        assert ds.decode(e,target) == born
        far = {f for f in neighbors if not f & e}
        reduced = ds.extensions(e,ds.base | {e} | (target-far))
        actual = {t for c in born for t in subsets(c-e,p)}
        assert not reduced & far and reduced | far == actual
        cases['steps'] += 1
        cases['mixed'] += sum(not f & e and f not in far for f in target)
        cases['clean'] += len(far)
        cases['unit'] += d == 1
        buckets.mark(e)
    return cases


def streams():
    rng = Random(2467)
    counts = Counter()
    for p in range(2,6):
        domain = set(range(2*p))
        cells = list(subsets(domain,p))
        for _ in range(22):
            rng.shuffle(cells)
            trial = cells[:rng.randrange(1, min(11,len(cells)))]
            for seq in (trial,[]):
                if not seq:
                    for f in trial:
                        if all(len(f-g)>=2 for g in seq):
                            seq.append(f)
                counts += run(set(cells)-set(seq),domain,p,seq)
        e,f = map(frozenset,(range(p),range(p,2*p)))
        counts += run(set(cells)-{e,f},domain,p,[f,e])
        if p>=4:
            # A third edit fits even at unit ridge load. Both outside arms
            # have to be identified before the dirty disjoint one.
            g = frozenset([0,1,*range(p,2*p-2)])
            counts += run(set(cells)-{e,f,g},domain,p,[g,f,e])
    return counts


def dynamic_faces(e,cur,public,p):
    # All witnesses of sizes up to 2p through an edited record. Compute
    # directly by subset tests, independent of the predicted link.
    pool = {v for v in public-e if all(f in cur for f in subsets(e | {v},p))}
    return {e | t for k in range(p+1) for t in subsets(pool,k)
            if all(f in cur for f in subsets(e | t,p))}


def peel(objects,witnesses,r,pred):
    live = set(objects)
    while True:
        scores = Counter()
        for s,req in witnesses:
            if req <= live:
                scores.update((x,s-r) for x in req)
        update = {x for x in live if pred(scores[x,1], scores[x,2], scores[x,3])}
        if update == live:
            return live
        live = update


def hosts():
    checks = steps = 0
    for p,n in ((2,2),(3,2),(3,1)):
        for typ in range(3):
            def allow(i,a,j,b):
                return (True, a == b or i != j, i+j+a+b != 1)[typ]
            nodes,base,writes,probes,legal,groups,domain = build(p,n,allow,p == 2)
            # Restrict the write family when needed to preserve the hit promise.
            choose = writes[:1] if typ != 1 else writes
            assert all(sum(legal(e|f) for f in choose)<=1 for e in probes)
            fixed = graph(base,p,writes+probes,{p})
            cur = set(base)
            previous = {}
            active = set()
            all_faces_now = set()
            for e in choose+probes:
                hit = {f for f in active if legal(f|e) and f in choose and e in probes}
                assert fixed[e] & active == hit
                cur.add(e)
                seen = dynamic_faces(e,cur,domain,p)
                wanted = predicted(e,active,legal,groups,domain,p)
                assert len(wanted) == p+len(hit)
                assert all(any(s <= b for b in wanted) for s in seen)
                assert all(all(f in cur for f in subsets(b,p)) for b in wanted)
                for b in wanted:
                    for x in e:
                        old = b-{x}
                        assert any(all(g in cur for g in subsets(old | {v},p))
                                   for v in domain-b)
                assert all(not all(g in cur for g in subsets(e | {v},p)) for v in nodes-domain)
                top = {a for a in seen if len(a)==2*p}
                normal = set().union(*(set(subsets(a-e,p)) for a in wanted if a-e not in hit))
                assert len(top) == len(normal)+len(hit)
                all_faces_now.update(seen)
                active.add(e)
                # Static objects assumed protected. Test the exact perturbed
                # coordinates and mixed predicates on dynamic objects.
                for r in range(p,2*p):
                    dyn = {a for a in all_faces_now if len(a)==r}
                    arms = [(len(a),set(subsets(a,r)) & dyn) for a in all_faces_now
                            if r<len(a)<=min(2*p,r+3)]
                    for kind in range(3):
                        for q in (1,2,4,9,16):
                            pred = lambda a,b,c: (min(a,b), a+c, c)[kind]>=q
                            key = (r,kind,q)
                            keep = peel(dyn,arms,r,pred)
                            before,live = previous.get(key,(set(),set()))
                            assert before & keep == live
                            previous[key] = dyn,keep
                            checks += bool(before)
                steps += 1
    return steps,checks


def staged():
    # Every column except the star through 0 is universal. In the star
    # only one selected row is compatible, at an arbitrary arrival time.
    n,p,k = 37,3,2
    family = code([list(range(i*n,(i+1)*n)) for i in range(p)])
    rng = Random(245)
    rng.shuffle(family)
    checks = 0
    for pos in (0,445,715,1200):
        special = family[pos]
        hit = lambda f,q: 0 not in q or f == special
        ds = MatchingIndex(family,hit,p,k,n,n)
        probes = [q for q in family if 0 in q]
        previous = None
        for i,f in enumerate(family):
            ds.mark(f)
            if previous != ds.phase or i in (pos-1,pos,pos+1,len(family)-1):
                for q in probes:
                    assert ds.ask(q) == int(i >= pos)
                    checks += 1
            previous = ds.phase
        assert ds.phase == 'ready'
    return checks


def reporting():
    # Disjoint rows on fresh ground sets, with two hits in different
    # phases. Every other column exceeds the budget later.
    p, k, n = 3, 2, 73
    rows = [frozenset(range(3*i,3*i+3)) for i in range(n*n)]
    cols = [frozenset({0,i+1,n+i+1}) for i in range(n)]
    # The columns form a star, hence the matching promise holds.
    selected = {rows[1],rows[1500]}
    def linked(f,q):
        return f in selected or (q != cols[0] and f not in rows[:6])
    ds = MatchingIndex(cols,linked,p,k,n,n,budget=2)
    checks = 0
    for i,row in enumerate(rows):
        ds.mark(row)
        if i%73 == 0 or i in (1,1500,len(rows)-1):
            result = ds.report(cols[0])
            assert len(result)==len(set(result)) and set(result)==selected & set(rows[:i+1])
            checks += 1
    assert ds.phase == 'ready'
    assert all(len(hits)<=3 for hits in ds.survive.values())
    return checks


def relations():
    count = 0
    for mask in range(512):
        rows = range(3)
        matrix = {j:{i for i in rows if (mask >> (i*3+j)) & 1} for j in rows}
        for subset in range(8):
            index = Buckets(rows,matrix,2)
            on = {s for s in rows if subset >> s & 1}
            for f in on:
                index.mark(f)
            for q in rows:
                ans = index.ask(q)
                assert len(set(ans))==len(ans) and set(ans)==on & matrix[q]
                count += 1
    return count


def protective():
    from math import comb
    from couple_host import shields
    cases = 0
    for p in range(2,6):
        group = {i:i//2 for i in range(4*p)}
        need = set(subsets(set(group),p-1))
        for points,colors in shields(group,p):
            assert len(colors) <= p-1
            assert not points or (not colors and len({group[x] for x in points})==1)
            need = {a for a in need if not (a <= points or
                    all(len(a & c) <= 1 for c in colors) and a <= set().union(*colors))}
        assert not need
        # Compare every support coordinate with the minimum profile.
        D,L = 9,5
        for r in range(1,p):
            for t in range(r+1):
                for i in range(r-t+1):
                    for u in range(p-r,D+2*p):
                        def ways(a,b):
                            return sum(comb(a,j)*L**j*comb(b,u-j)
                                       for j in range(min(u,a)+1))
                        baseline = ways(2*(p-1)-r,D)
                        assert ways(2*(p-1)-t-i,D-r+t+i) >= baseline
                        assert ways(p-1-i,D-r+t+i) <= baseline
                        cases += 1
    return cases


if __name__ == '__main__':
    print('Shield bounds',protective(),flush=True)
    print('Two-hit reports',reporting(),flush=True)
    print('Staged queries',staged(),flush=True)
    print('Bucket queries',relations(),flush=True)
    print('General streams',streams(),flush=True)
    print('Host edits and conditional layer checks',hosts(),flush=True)
    print('PASS. Compatibility, repairs, raw counts, frozen hosts and buckets.')
