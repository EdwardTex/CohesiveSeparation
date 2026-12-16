"""Regular bipartite hosts for two different online counting tasks."""

from itertools import product
from sparse_stream import adjacency


def row_host(data):
    """Twinned rows with private new columns and one permanent isolate."""
    r, s = len(data), len(data[0])
    assert all(len(row) == s for row in data)
    rows, cols = set(range(2*r)), set(range(2*s+r+1))
    edges = {(i, j) for i in rows for j in range(2*s)
             if j >= s or data[i//2][j]}
    return rows, cols, edges, [(2*i, 2*s+i) for i in range(r)]


def regular(edges, d):
    """Preserve the stars of saturated vertices. No new old-old cell."""
    left,right = adjacency(edges)
    size = max(len(left),len(right),d)
    rows,cols = list(left),list(right)
    rows.extend(('blank',i) for i in range(size-len(rows)))
    cols.extend(('blank',i) for i in range(size-len(cols)))
    out = set(edges)
    def fresh(i):
        return ('new',i % size)

    a = b = 0
    for v in rows:
        for _ in range(d-len(left[v])):
            out.add((v,fresh(a)))
            a += 1
    for v in cols:
        for _ in range(d-len(right[v])):
            out.add((fresh(b),v))
            b += 1
    assert a == b
    whole,extra = divmod(a,size)
    for i in range(size):
        for offset in range(int(i<extra),d-whole):
            out.add((fresh(i),fresh(i+offset)))
    assert all(len(part)==2*size and all(len(s)==d for s in part.values())
               for part in adjacency(out))
    return out


def matrix_host(data, observer):
    """Writes are indexed by rows and probes by columns of a square matrix."""
    n = len(data)
    assert all(len(r)==n for r in data)
    d = 4*n+10
    us = [[('u',i,k) for k in range(2)] for i in range(n+int(observer))]
    xs = [[('x',j,k) for k in range(2)] for j in range(n+2*int(observer))]
    vs = [[('v',i,k) for k in range(2)] for i in range(n)]
    ys = [[('y',j,k) for k in range(2)] for j in range(n)]
    z = ('z',)
    e = set()
    for i,u in enumerate(us):
        for j,y in enumerate(ys):
            if i==n or data[i][j]:
                e.update(product(u,y))
    for x in xs:
        for v in vs:
            e.update(product(x,v))
    if observer:
        e.update((r,z) for pair in us+xs for r in pair)
    else:
        # A square whose first corner is the unique middle cell of a write.
        for i in range(n):
            a,b = ('a',i),('b',i)
            t,s = ('t',i),('s',i)
            e.update(product([a,b],[t,s]))
            e.update((r,t) for r in us[i])
            e.update((a,c) for c in vs[i])

    left,right = adjacency(e)
    for side,(twins,neighbours) in enumerate(((us+xs,left),(vs+ys,right))):
        for j,pair in enumerate(twins):
            assert neighbours[pair[0]] == neighbours[pair[1]]
            missing = d-len(neighbours[pair[0]])
            assert missing >= 1
            padding = [('guard',j)] + [('fill',pair[0][0],i) for i in range(missing-1)]
            e.update(product(padding,pair) if side else product(pair,padding))
    return (regular(e,d),d,[(us[i][0],vs[i][0]) for i in range(n)],
            [(xs[j][0],ys[j][0]) for j in range(n)],z)
