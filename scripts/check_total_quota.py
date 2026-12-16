"""Check the two thresholds from the original typed records."""
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

from total_quota import Total, TotalHost
from check_cover_family import evaluate, MATRIX


def receipts(rule, records, guards):
    types, higher = defaultdict(list), defaultdict(set)
    for x,y,a in records:
        assert x < y
        types[x,y].append((x,y,a))
        higher[x].add(y)
    for a,b in types:
        for c in higher[a] & higher[b]:
            for tri in product(types[a,b], types[b,c], types[a,c]):
                for i, x in enumerate(tri):
                    if x in guards:
                        continue
                    y,z = tri[i-1],tri[i-2]
                    vertex, = set(y[:2]) & set(z[:2])
                    yield x,y,z,vertex,rule.r[x[2],y[2],z[2]]


def solution(r, records, rows, fixed, event_roles):
    live = records
    while True:
        keys = defaultdict(set)
        for x,y,z,w,js in rows:
            if x in live and y in live and z in live:
                for j in js:
                    keys[x,j].add((y,z) if j in event_roles else w)
        after = fixed | {x for x in live-fixed if all(
            len(keys[x,j]) >= k for j,k in enumerate(r.need))}
        if after == live:
            return live
        live = after


def verify(h, matrix=None, dag=None, mixed=False):
    r = h.rules
    assert (matrix is None) != (dag is None)
    base = h.records-set(h.edits.values())
    duplicates = Counter(e[:2] for e in base)
    assert all(duplicates[e[:2]] == 1 for e in h.edits.values())
    assert {e[:2] for e in h.records} == set(duplicates)
    if h.expand:
        # Prove that all guarded sides survive by checking their own triangles
        # before contracting them. Vertex counts also certify event counts.
        assert solution(r,h.permanent,receipts(r,h.permanent,set()),set(),set()) == h.permanent
    rows = list(receipts(r,h.records,h.permanent))
    old = base & (h.permanent | h.guarded)
    masks = [set(r.roles) if h.events else set()]
    if mixed:
        assert not h.events or r.partition
        masks += [{j for j,on in enumerate(bits) if on} | ({r.index} if h.events else set())
                  for bits in product((0,1), repeat=r.index)]
    states = {}
    for mask in product((False,True), repeat=len(h.edits)):
        on = {k for k,b in zip(h.edits,mask) if b}
        records = base | {h.edits[k] for k in on}
        for k in on:
            x, peers = h.peers[k]
            assert len(peers)+1 == (r.limit if h.events else r.total)
            def star(v):
                return {(a if b == v else b,t) for a,b,t in records if v in (a,b)}
            assert all(star(x)==star(v) for v in peers)
        expect = (any((0,i) in on and (1,j) in on for i,j in matrix)
                  if matrix is not None else bool(on) and evaluate(dag))
        live = solution(r, records, rows, h.permanent, masks[0])
        for keys in masks[1:]:
            assert solution(r, records, rows, h.permanent, keys) == live
        assert (h.probe in live) == expect
        if not expect:
            assert live == old | (records & h.guarded)
        states[frozenset(on)] = expect,live
    checked = 0
    for on,(hit,live) in states.items():
        for k in on:
            was,pre = states[on-{k}]
            if not was:
                assert bool(live-pre-{h.edits[k]}) == hit
                checked += 1
    return checked, len(h.records)


def matrix(r, events, full=False, expand=False):
    m = MATRIX if full else {(0,0)}
    h = TotalHost(r,events,expand)
    h.product(m)
    return verify(h,matrix=m,mixed=full and r.partition)


def circuits(r, events):
    count = 0
    for op,l,b in product(('and','or'),(False,True),(False,True)):
        h = TotalHost(r,events)
        dag = (l,b,(op,0,1))
        h.circuit(dag,mode='feedback')
        count += verify(h,dag=dag,mixed=r.partition)[0]
    return count


def signed(k,l,total):
    return Total(range(2), (k,l), total, {p:{sum(p)%2} for p in product(range(2), repeat=3)})


def exhaustive():
    counts = Counter()
    for code in product(range(2),repeat=6):
        table = {(a,b,c): {code[3*a+b+c]} for a,b,c in product(range(2),repeat=3)}
        for quotas in [(1,1),(2,1),(1,3)]:
            if any(len(set(part)) < 2 for part in (code[:3],code[3:])):
                continue
            for t in range(1,sum(quotas)+3):
                r = Total(range(2),quotas,t,table)
                r.certify()
                counts['bases'] += 1
                if t == sum(quotas)+1:
                    for events in (False, True):
                        counts['transitions'] += matrix(r,events)[0]
    return counts


def caps(r):
    # Test the threshold without using the generated minimal bags.
    pairs = list(combinations(r.u,2))+[(a,a) for a in r.u]
    for a in r.u:
        def valid(v):
            return all(sum(n for p,n in zip(pairs,v) if i in r.r[(a,)+p]) >= k
                       for i,k in enumerate(r.need))
        lower = False
        for v in product(range(max(r.need)+1),repeat=len(pairs)):
            if valid(v):
                assert valid([min(n,r.limit) for n in v])
                if not valid([min(n,r.limit-1) for n in v]):
                    lower = True
        if a == r.front[0]:
            assert lower


def overlap():
    rand = Random(170259)
    counts = Counter()
    for _ in range(120):
        table = {}
        for a,b,c in product(range(2),repeat=3):
            if b <= c:
                mask = rand.randrange(7)
                table[a,b,c] = table[a,c,b] = {j for j in range(3) if mask >> j & 1}
        if any(len(set().union(*(s for (u,_,_),s in table.items() if u == a))) < 3
               for a in range(2)):
            continue
        r = Total(range(2),(1,2,1),rand.randrange(3,7),table)
        r.certify()
        caps(r)
        counts['point'] += matrix(r,False)[0]
        if r.ready:
            counts['event'] += matrix(r,True)[0]
        else:
            counts['upper-only rules'] += 1
    return counts


def three_colours():
    # Same palette as the examples in the theorem. Either pay the sum
    # modulo three, or pay all roles except that sum.
    indices = range(3)
    rows = {p: {sum(p) % 3} for p in product(indices, repeat=3)}
    partition = Total(indices, (1,1,1), 3, rows)
    partition.certify()
    assert partition.limit == 1
    overlapping = Total(indices, (1,1,1), 5, {p: set(indices)-v for p,v in rows.items()})
    assert overlapping.certify() and overlapping.limit == 4
    return matrix(partition, False), matrix(overlapping, True)


if __name__ == '__main__':
    print('Three colours', three_colours())
    for k,l,t in [(1,1,2),(1,1,3),(2,1,4),(2,2,6)]:
        r = signed(k,l,t)
        r.certify()
        caps(r)
        print('Signed', (k,l,t), 'limits', t,r.limit)
        for event in (False,True):
            if not event or t > k+l:
                print('matrix and circuits', event, matrix(r,event,True), circuits(r,event))
    print('Binary census', exhaustive())
    print('Simultaneous receipts', overlap())
    print('Expanded point guards', matrix(signed(1,1,2),False,expand=True))
    print('Expanded event guards', matrix(signed(1,1,3),True,expand=True))
