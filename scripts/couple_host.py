"""p row groups and p column groups. Static blocks are optional in tests."""

from itertools import product
from fork_index import subsets


def code(groups):
    n = len(groups[0])
    return [frozenset(group[i] for group,i in zip(groups,coords))
            for coords in product(range(n),repeat=len(groups))
            if sum(coords) % n == 0]


def build(p,n,allow,protect=True):
    assert p >= 2 and n >= 1
    group, data = {}, {}
    def fresh(i,count):
        seq = list(range(len(group),len(group)+count))
        group.update((x,i) for x in seq)
        return seq
    rows,cols = [],[]
    for i in range(2*p):
        seq = fresh(i,n)
        (rows if i < p else cols).append(seq)
        data.update((v,pos) for pos,v in enumerate(seq))
        fresh(i,1 if i < p else p*(n+1))
    public = set(group)
    sides = {v for v in public if group[v]<p}
    def linked(a,b):
        return a not in data or b not in data or allow(group[a],data[a],group[b]-p,data[b])
    def legal(s):
        return all(linked(a,b) for a in s & sides for b in s-sides)
    def transverse(f):
        return {group[v] for v in f} in (set(range(p)),set(range(p,2*p)))
    base = {f for f in subsets(public,p) if not transverse(f) and legal(f)}
    points = set(public)
    if protect:
        for i,j in product(range(p),range(p,2*p)):
            fresh_points = set(range(len(points),len(points)+len(public)+1))
            points.update(fresh_points)
            region = {v for v in public if group[v] not in (i,j)}
            for f in subsets(fresh_points | region,p):
                if f & fresh_points and legal(f & region):
                    base.add(f)
    return points,base,code(rows),code(cols),legal,group,public


def predicted(e,active,legal,group,public,p):
    is_row = group[min(e)] < p
    others = range(p,2*p) if is_row else range(p)
    pool = {x for x in public if group[x] in others and legal(e | {x})}
    regular = {e | {x for x in pool if group[x]!=i} for i in others}
    crossed = {e | f for f in active if f <= pool}
    return regular | crossed


def shields(group, p):
    """Return the public part of each low-rank shield, before padding.

    Entries are (public singleton points, disjoint public color classes).
    Each block will have D singleton parts and 2(p-1) large parts.
    """
    public = set(group)
    classes = [{v for v in public if group[v] == i} for i in range(2*p)]
    if p <= 3:
        for part in classes:
            yield part, []
        if p == 3:
            for i in range(2*p):
                for j in range(i):
                    yield set(), [classes[i], classes[j]]
        return
    # Greedy conditional expectation on the number of newly separated sets.
    from math import factorial
    q = p-1
    pending = set(subsets(public,q))
    while pending:
        colors = {}
        for v in sorted(public):
            def potential(c):
                colors[v] = c
                value = 0
                for edge in pending:
                    seen = [colors[x] for x in edge if x in colors]
                    if len(seen) == len(set(seen)):
                        value += factorial(q-len(seen))*q**len(seen)
                return value
            colors[v] = max(range(q), key=potential)
        yield set(), [{x for x in public if colors[x]==i} for i in range(q)]
        pending = {e for e in pending if len({colors[x] for x in e}) < q}
