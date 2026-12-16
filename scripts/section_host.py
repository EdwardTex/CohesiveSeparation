"""Two sides with a missing simplex on each. See docs/SECTIONS.md."""

from itertools import combinations
from fork_index import subsets


def public(p, t, keep):
    """keep=True gives t vs t+1 births, False gives t vs one."""
    assert 2 <= t <= p
    points = set()
    forbidden = set()

    def group(n):
        out = frozenset(range(len(points), len(points)+n))
        points.update(out)
        return out

    def side(size):
        core = group(t)
        reserves = set()
        for x in sorted(core):
            batch = group(size)
            forbidden.update(frozenset((v,u)) for v in batch for u in reserves | {x})
            reserves.update(batch)
        return core

    z = group(p-t)
    a, x = side(int(keep)), side(2)
    write, probe = z | a, z | x
    base = {f for f in subsets(points, p)
            if f not in (write, probe) and all(g not in forbidden for g in subsets(f, 2))}
    return points, base, write, probe


def protect(points, base, p, static_maxima):
    """Complete static maximal faces to private blocks, including short faces."""
    size = len(points)+1
    vertices = set(points)
    records = set(base)
    for face in static_maxima:
        fresh = set(range(len(vertices), len(vertices)+size-len(face)))
        vertices.update(fresh)
        records.update(map(frozenset, combinations(fresh | face, p)))
    return vertices, records
