"""Joint test of a physical address program and a global transversal query."""
from itertools import combinations, product

from check_parts import core, edge
from check_three_profiles import adjacency
from probe_program import Program


def attach(g):
    """Two inputs and one witness. The formula requires the two inputs.
    The third clause checks the case of a three-position selector part.
    """
    x, z = g.keys[0]
    y = [z, g.keys[1][1]]
    assert x == g.keys[1][0]
    spare = g.spare
    taken = {g.key, spare, *(g.colors[v] for v in y)}
    colors = [j for j in range(g.p) if j not in taken]
    var = [g.colors[v] for v in y] + [colors.pop()]
    groups = [[(x, {})]]
    for i, part in enumerate(var):
        t = y[i] if i < 2 else g.vertex(part)
        groups.append([(t, {i: True}), (g.vertex(part), {i: False})])
    for clause in [[0], [1], [0, 1, 2]]:
        part = colors.pop()
        items = []
        for i, v in enumerate(clause):
            word = {u: u == v for u in clause[:i+1]}
            items.append((g.vertex(part), word))
        groups.append(items)
    groups += [[(g.vertex(j), {})] for j in [spare, *colors]]
    assert len(groups) == g.p
    for a, b in combinations(groups, 2):
        for (u, s), (v, t) in product(a, b):
            if edge(u, v) not in g.keys and all(t.get(i, z) == z for i, z in s.items()):
                g.link(u, v)
    for v in [x, *y]:
        sides = []
        for side in range(2):
            parts = []
            for j in range(g.p):
                parts.append([v if (not side and not i and j == g.colors[v])
                              else g.vertex(j) for i in range(1 if j == spare else 2)])
            sides.append(parts)
        for i, a in enumerate(sides[0]):
            for j, b in enumerate(sides[1]):
                if i != j:
                    for u, w in product(a, b):
                        g.link(u, w)


def count(g, edges):
    adj = adjacency(edges)

    def visit(parts, vertices):
        if not parts:
            return 1
        buckets = {j: [] for j in parts}
        for v in vertices:
            if g.colors[v] in buckets:
                buckets[g.colors[v]].append(v)
        j = min(parts, key=lambda c: len(buckets[c]))
        return sum(visit(parts-{j}, vertices & adj[v]) for v in buckets[j])
    return visit(set(range(g.p)), set(adj))


def check():
    g = Program(1, 2, [('in', 0), ('in', 1), ('bit', 0, 0), ('bit', 0, 1),
                        ('and', 0, 2), ('and', 1, 3), ('or', 4, 5)])
    # The spare coordinate is active at two. Supply it to the guard.
    guard = next(v for v, c in enumerate(g.colors) if c == g.guard)
    adj = adjacency(g.edges)
    contact, = [v for v in adj[guard] if g.colors[v] == g.spare]
    partner = next(v for v in range(g.count, len(g.colors))
                   if v != contact and g.colors[v] == g.spare
                   and adj[v] == adj[contact]-{guard})
    g.link(guard, partner)
    attach(g)
    a, b = g.pairs[0]
    probes = set()
    for i, j, h in product((1, 2), repeat=3):
        t = [1]*g.p
        t[a], t[b], t[g.spare] = i, j, h
        probes.add(tuple(t))
        for c in set(range(g.p))-{a, b, g.spare}:
            v = t.copy()
            v[c] = 2
            probes.add(tuple(v))
    full = g.edges | set(g.keys)
    for c in range(g.p):
        t = [1]*g.p
        t[c] = 3
        assert not core(g.colors, full, t)
    for m in range(4):
        edges = g.edges | {e for i, e in enumerate(g.keys) if m >> i & 1}
        assert count(g, edges) == 2*(m == 3)
    for t in probes:
        ok = t[g.spare] == 2 and t[a]+t[b] == 3 and sum(t) == g.p+2
        before = core(g.colors, g.edges, t)
        for m in range(1, 4):
            edges = g.edges | {e for i, e in enumerate(g.keys) if m >> i & 1}
            after = core(g.colors, edges, t)
            assert before <= after
            assert (before != after) == bool(ok and (m >> (t[a]-1) & 1))
    print('PASS.', g.p, 'parts,', len(g.edges), 'initial edges,', len(probes),
          'quotas across all four masks and each single-coordinate overflow.')


if __name__ == '__main__':
    check()
