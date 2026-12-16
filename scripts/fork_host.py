"""Construct the four cliques, support blocks, optional cone and rank lift."""

from itertools import combinations, product


def host(matrix, first=True, second=True, apex=True):
    n = len(matrix)
    assert n >= 1 and all(len(row) == n for row in matrix)
    vertices, edges = set(), set()

    def clique(k):
        c = list(range(len(vertices), len(vertices)+k))
        vertices.update(c)
        edges.update(map(frozenset, combinations(c, 2)))
        return c

    def join(c, b):
        edges.update(map(frozenset, product(c, b)))

    u, v, x, y = [clique(k) for k in (n+2, n+2, 2*n+4, 2*n+4)]
    classes = [u, v, x, y]
    for rows, cols in product((u,v), (x,y)):
        edges.update(frozenset((a,b)) for i,a in enumerate(rows) for j,b in enumerate(cols)
                     if i >= n or j >= n or matrix[i][j])
        if first:
            q = clique(2*len(x)+2)
            join(q, rows+cols)
            classes.append(q)
    if second:
        width = len(vertices)+1
        for c in classes:
            join(clique(width-len(c)), c)
    z = None
    if apex:
        z = len(vertices)
        join([z], vertices)
        vertices.add(z)
    writes = [frozenset((u[i],v[i])) for i in range(n)]
    probes = [frozenset((x[j],y[j])) for j in range(n)]
    return vertices, edges, writes, probes, z, (u,v,x,y)


def lift(vertices, edges, p):
    """Share one large clique per omitted anchor and one along all anchors."""
    assert p >= 2
    n = max(vertices)+1
    anchor = frozenset(range(n, n+p-2))
    points = set(vertices) | anchor
    records = {anchor | e for e in edges}
    if not anchor:
        return points, records, anchor
    public = points.copy()
    size = len(public)+1
    for region in [public-{a} for a in anchor]+[anchor]:
        block = region | set(range(len(points), len(points)+size-len(region)))
        points.update(block)
        records.update(map(frozenset, combinations(block, p)))
    return points, records, anchor
