"""Exhaust small sections, codecs, guarded rank examples and arbitrary histories."""

from collections import Counter
from itertools import product
from random import Random

from check_facet_rows import all_faces, maximal
from check_fork import mode
from fork_index import subsets
from section_host import public, protect
from section_index import SectionIndex, train, section, score


def width(family, e):
    """Compute the obstruction rank on points individually allowed."""
    domain = set().union(*family) - e
    ok = lambda a: any(a <= c for c in family)
    return max([1]+[t for t in range(2, len(domain)+1) for a in subsets(domain,t)
                    if not ok(a) and all(ok(a-{v}) for v in a)])


def replay(domain, base, p, steps):
    now = set(base)
    degree = Counter()
    answers = []
    for e in steps:
        now.add(e)
        degree.update(subsets(e, p-1))
        answers.append({c for c in maximal(all_faces(domain, now, p)) if e <= c})
    k = max(3, max(map(len, answers)))
    ds = SectionIndex(domain, base, p, k, max(degree.values()))
    for e, want in zip(steps, answers):
        ds.start(e)
        found = ds.recover(e)
        assert len(found) == len(want) and set(found) == want
        assert set(ds.recover(e, width(want,e))) == want
        pure = section(want,e,min(k,p))
        assert ds.pure(e,pure) == want
        assert set(ds.from_row(e,section(want,e,k-1))) == want
        if k-1 <= p:
            top = sum(len(a) == k-1 for a in pure)
            assert ds.count(e,top) == len(want)
            if ds.k == p+1 and ds.d == 1:
                assert ds.raw(e,len(want)) == top
    return len(steps)


def random_tests():
    rng = Random(1663)
    cases = 0
    for p in range(2,6):
        n = p+4
        domain = set(range(n))
        cells = list(subsets(domain,p))
        for _ in range(40):
            rng.shuffle(cells)
            m = rng.randrange(2,len(cells))
            cases += replay(domain,set(cells[m:]),p,cells[:m])
    return cases


def codecs():
    total = 0
    for p in (2,3):
        domain = set(range(p+3))
        e = frozenset(range(p))
        f = list(subsets(domain,p))
        rows = set()
        if p == 2:
            choices = product((0,1), repeat=len(f))
        else:
            rng = Random(7)
            choices = ([rng.randrange(2) for _ in f] for i in range(600))
        for bits in choices:
            graph = {g for g,x in zip(f,bits) if x} | {e}
            ans = {c for c in maximal(all_faces(domain,graph,p)) if e <= c}
            for r in range(1,p+1):
                rows.add(section(ans,e,r))
            total += 1
        weights, table = train(domain,rows)
        for row in rows:
            assert table[score(row,weights)] == row
    return total


def guards(faces, write, probe, p):
    """Independently peel the dynamic part when all static objects survive."""
    checks = 0
    before, after = faces
    for r in range(p, max(before)):
        def system(snapshot):
            objects = {c for c in snapshot.get(r,()) if write <= c or probe <= c}
            arms = [(k, set(subsets(c,r)) & objects)
                    for k in (r+1,r+2) for c in snapshot.get(k,())
                    if write <= c or probe <= c]
            return objects, arms
        old, a = system(before)
        new, b = system(after)
        for op in (min,max,lambda x,y:x,lambda x,y:y):
            for cutoff in range(1,17):
                pred = lambda x,y: op(x,y) >= cutoff
                assert mode(a,old,r,pred) == mode(b,new,r,pred) & old
                checks += 1
    return checks


def boxes():
    count = 0
    for p,d in ((2,2),(2,3),(3,2)):
        groups = [range(i*d,(i+1)*d) for i in range(p)]
        spare = range(p*d,p*d+p)
        e = frozenset(range(p*d+p,p*d+2*p))
        domain = set(range(p*d+2*p))
        changes = list(map(frozenset, product(*groups)))
        forbidden = set(subsets(spare,2)) | {frozenset((u,v))
                     for u,g in zip(spare,groups) for v in g}
        base = {f for f in subsets(domain,p)
                if f != e and f not in changes and all(g not in forbidden for g in subsets(f,2))}
        known = {c for c in maximal(all_faces(domain,base|{e},p)) if e <= c}
        assert len(known) == p
        for sizes in product(range(1,d+1), repeat=p):
            steps = list(map(frozenset,product(*(g[:n] for g,n in zip(groups,sizes)))))
            ds = SectionIndex(domain,base,p,p+1,d)
            for f in steps:
                ds.start(f)
                assert len(ds.recover(f)) == p
            ds.start(e)
            actual = {c for c in maximal(all_faces(domain,base|{e}|set(steps),p)) if e <= c}
            assert known <= actual and len(actual) == p+1
            assert section(actual,e,p)-section(known,e,p) == set(steps)
            assert set(ds.recover(e)) == actual
            count += 1
    return count



def doubled():
    # Duplicate one core point with identical pair restrictions, permitting
    # the two copies together. Two missing transversals share a ridge.
    cases = 0
    for p in (2,3,4):
        domain, base, f, e = public(p,p,True)
        x, twin = min(f), len(domain)
        same = (f-{x}) | {twin}
        pairs = set().union(*(set(subsets(g,2)) for g in base | {e,f}))
        domain.add(twin)
        def allowed(g):
            return all(a in pairs for a in subsets((g-{twin})|{x},2))
        base.update(g | {twin} for g in subsets(domain-{twin},p-1)
                    if allowed(g) and g | {twin} != same)
        answers = []
        for extras in ({e},{e,f},{e,f,same}):
            answers.append({s for s in maximal(all_faces(domain,base | extras,p)) if e <= s})
        known, one, two = answers
        assert (len(known),len(one),len(two)) == (p,p+1,p+1)
        assert known <= one and known <= two
        assert section(two,e,p)-section(known,e,p) == {f,same}
        assert section(one,e,p)-section(known,e,p) == {f}
        # Preloading one transversal enables the early return in raw().
        ds = SectionIndex(domain,base | {same},p,p+1,1)
        ds.start(f)
        ds.start(e)
        assert ds.raw(e,p+1,list(known)) == len({t for c in two for t in subsets(c-e,p)})
        replay(domain,base,p,[f,same,e])
        cases += 1
    return cases



def examples():
    cases = checks = 0
    for p,t in ((2,2),(3,2),(3,3),(4,3),(4,4)):
        for keep in (True, False):
            domain, graph, f, e = public(p,t,keep)
            a,b,c,d = [all_faces(domain,graph | extra,p)
                       for extra in (set(),{f},{e},{f,e})]
            answers = [{s for s in maximal(g) if e <= s} for g in (c,d)]
            assert list(map(len,answers)) == [t,t+1 if keep else 1]
            assert len({s for s in maximal(b) if f <= s}) == t
            assert section(answers[0],e,t-1) == section(answers[1],e,t-1)
            assert section(answers[0],e,t) ^ section(answers[1],e,t) == {f-e}
            assert not any(f <= x for x in maximal(b)-maximal(d))
            checks += guards((b,d),f,e,p)
            for seq in ([e],[f,e]):
                replay(domain,graph,p,seq)
            ds = SectionIndex(domain,graph,p,t+1,1)
            for event in (f,e):
                ds.start(event)
            old = sorted(answers[0],key=sorted)
            if keep:
                # Force the last missing tuple to have all t private rows.
                seed = ds.search(e,old,t,p)
                assert seed == e | f
                if p == t:
                    expected = len({a for c in answers[1] for a in subsets(c-e,p)})
                    assert ds.raw(e,len(answers[1]),old) == expected
                assert ds.search(e,old,t-1,p) is None
            if p == 2:
                nodes, edges = protect(domain,graph,p,maximal(a))
                old = maximal(all_faces(nodes,edges,p))
                for event in (f,e):
                    edges.add(event)
                    new = maximal(all_faces(nodes,edges,p))
                    assert old <= new
                    assert len(new-old) == (t if event == f else len(answers[1]))
                    old = new
            cases += 1
    return cases,checks


if __name__ == '__main__':
    print('Residual boxes',boxes(),flush=True)
    print('Ridge load two',doubled(),flush=True)
    print('Codec snapshots',codecs(),flush=True)
    print('Tight pairs and old layer comparisons',examples(),flush=True)
    print('Random prefixes',random_tests(),flush=True)
    print('PASS. Section recovery, score, unweighted last comparison and freezing.')
