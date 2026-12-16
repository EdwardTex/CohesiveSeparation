"""Recompute positive multipartite profiles from physical graphs."""
from collections import defaultdict, deque
from itertools import combinations, product, permutations


def subsets(items):
    for bits in product((0, 1), repeat=len(items)):
        yield {e for e, b in zip(items, bits) if b}


def edge(x, y):
    return min(x, y), max(x, y)


def peel(objects, asks, contributions, t):
    live = set(objects)
    counts = {x: [0]*len(t) for x in live}
    remove = defaultdict(list)
    for x, color, deps in contributions:
        counts[x][color] += 1
        for y in deps:
            remove[y].append((x, color, deps))
    bad = deque(x for x in live if any(counts[x][c] < t[c] for c in asks(x)))
    while bad:
        y = bad.popleft()
        if y not in live:
            continue
        for x, c, deps in remove[y]:
            if x in live and all(z in live for z in deps):
                counts[x][c] -= 1
                if counts[x][c] < t[c]:
                    bad.append(x)
        live.remove(y)
    return live


def core(colors, edges, t):
    deps = ((x, colors[y], (y,)) for a, b in edges for x, y in ((a, b), (b, a)))
    return peel(range(len(colors)), lambda x: set(range(len(t)))-{colors[x]}, deps, t)


def truss(colors, edges):
    neighbors = [set() for _ in colors]
    for x, y in edges:
        assert x < y and colors[x] != colors[y]
        neighbors[x].add(y)
        neighbors[y].add(x)
    deps = [((x, y), colors[z], (edge(x, z), edge(y, z)))
            for x, y in edges for z in neighbors[x] & neighbors[y]]

    def at(t):
        def asks(e):
            return set(range(len(t))) - {colors[e[0]], colors[e[1]]}
        return peel(edges, asks, deps, t)
    return at


def sites(n, arcs):
    colors = [0, 1, 0, 1, 2, 2, 2] * n
    fixed = [(0, 3), (1, 2), (0, 4), (0, 5), (1, 4), (1, 5), (2, 6), (3, 6)]
    edges = {(7*i+x, 7*i+y) for i in range(n) for x, y in fixed}
    edges.update(edge(7*i, 7*j+1) for i, j in arcs)
    return colors, edges


def glue(colors, pairs):
    # Both orientations have their own block, as in the Lean encoding.
    out = set()
    for a, b in sorted(pairs):
        for x, y in ((a, b), (b, a)):
            ids = list(range(len(colors), len(colors)+8))
            colors.extend(i//2 for i in range(8))
            ids[2*colors[x]], ids[2*colors[y]] = x, y
            out.update(edge(i, j) for i, j in combinations(ids, 2)
                       if colors[i] != colors[j] and edge(i, j) != (a, b))
    return out


def active(n, arcs):
    live = set(range(n))
    while True:
        new = {i for i in live if any((i, j) in arcs for j in live)
               and any((j, i) in arcs for j in live)}
        if live == new:
            return {7*i+j for i in live for j in (0, 1, 4, 5)}
        live = new


def probes(p):
    # The 1..2 box and its minimal upper boundary suffice by monotonicity.
    yield from product((1, 2), repeat=p)
    for c in range(p):
        yield tuple(3 if i == c else 1 for i in range(p))


def check_core():
    for arcs in subsets(list(permutations(range(3), 2))):
        colors, edges = sites(3, arcs)
        for t in probes(3):
            expected = {(1, 1, 1): set(range(21)), (1, 1, 2): active(3, arcs)}
            assert core(colors, edges, t) == expected.get(t, set())


def check_nine(before, xy):
    # Enumerate cliques in the actual common neighborhood of the missing pair.
    from check_online import maximal_cliques
    x, y = xy
    neighbors = defaultdict(set)
    for i, j in before:
        neighbors[i].add(j)
        neighbors[j].add(i)
    common = neighbors[x] & neighbors[y]
    tagged = maximal_cliques(common, {e for e in before if set(e) <= common})
    assert len(tagged) == 9
    for t in tagged:
        for v in xy:
            face = t | {v}
            assert set.intersection(*(neighbors[w] for w in face))


def check_cone():
    candidates = list(permutations(range(2), 2))
    colors, pairs = sites(2, candidates)
    hub = len(colors)
    colors.append(3)
    spokes = {(i, hub) for i in range(hub)}
    middle = glue(colors, pairs)
    outside = glue(colors, middle)
    assert len(middle) == 2*23*len(pairs) and len(outside) == 2*23*len(middle)
    for arcs in subsets(candidates):
        _, current = sites(2, arcs)
        plain = current | middle | outside
        for xy in pairs - current:
            check_nine(plain | spokes, xy)
        at = truss(colors, plain | spokes)
        for t in probes(4):
            expected = set()
            if max(t) <= 2:
                expected = plain.copy()
                if t[:3] == (1, 1, 1):
                    expected.update(spokes)
                if t[:3] == (1, 1, 2):
                    expected.update((i, hub) for i in active(2, arcs))
            assert at(t) == expected, (arcs, t)


def cycle(edges):
    # Independent undirected cycle test by component merging.
    component = list(range(8))
    for a, b in edges:
        x, y = component[a], component[b]
        if x == y:
            return True
        component = [y if v == x else v for v in component]
    return False


def check_probe():
    # Rows 0..3, columns 4..7, q=8, q'=9, w=10, z=11, backups 12,13.
    colors = [0]*4 + [1]*4 + [0, 0, 2, 2, 2, 2]
    for matrix in subsets(list(product(range(2), repeat=2))):
        base = {(i, j) for i in range(4) for j in range(4, 8)
                if (i//2, (j-4)//2) in matrix}
        base.update((i, 10) for i in range(9))
        base.update(product(range(4, 8), (8, 9, 12, 13)))
        base.update(product((8, 9), (12, 13)))
        for chosen in subsets(list(range(8))):
            g = base | {(i, 11) for i in chosen}
            present = {(a, b) for a, b in base if a in chosen and b in chosen}
            # Positive outputs are required only after both clones are inserted.
            # In a partial frame, the 2-truss test requires a cycle among active copies.
            signal = (8, 10) in truss(colors, g)((2, 2, 2))
            assert signal == cycle(present), (matrix, chosen)
            if all((i ^ 1) in chosen for i in chosen):
                assert signal == bool(present)
            if not present:
                assert not any(edge(i, j) in base for i, j in combinations(chosen, 2))


def check_flag():
    from triangle_flag import TriangleFlag
    from random import Random

    rng = Random(915)
    for n, cap in ((32, 64), (64, 240), (80, 360)):
        for preset in (0, cap//3, cap//2):
            # Concentrate many insertions on the same vertices to force promotion.
            candidates = [(i, j) for i, j in combinations(range(n), 2) if i < (3 if n == 32 else 6)]
            rng.shuffle(candidates)
            flag = TriangleFlag(n, cap, candidates[:preset])
            for x, y in candidates[preset:cap]:
                expected = bool(flag.adj[x] & flag.adj[y])
                assert flag.insert(x, y) == expected
                for a, b in combinations(flag.heavy, 2):
                    assert flag.counts[a, b] == len(flag.adj[a] & flag.adj[b])
                    assert flag.common[a, b] == bool(flag.adj[a] & flag.adj[b])
            assert flag.heavy


def circuit(productions):
    colors = []
    edges = set()

    def point(c):
        colors.append(c)
        return len(colors)-1

    def cable(x, y):
        z = point(2)
        edges.update((edge(x, z), edge(y, z)))

    high_a, low_a, high_b, low_b = ([point(c), point(c)] for c in (0, 0, 1, 1))
    for bit in (0, 1):
        edges.add(edge(high_a[bit], high_b[1-bit]))
        edges.add(edge(low_a[bit], low_b[1-bit]))
        for _ in range(2):
            cable(high_a[bit], high_b[bit])
        cable(low_a[bit], low_b[bit])
    right = [point(1) for _ in range(1+len(productions))]
    for y in right:
        edges.add(edge(low_a[0], y))
        for _ in range(2):
            cable(high_a[0], y)

    def term(i, j):
        a = point(0)
        edges.add(edge(a, high_b[0]))
        cable(a, right[i])
        cable(a, right[j])
        return a

    for i, terms in enumerate(productions, 1):
        for x, y in terms:
            edges.add(edge(term(x, y), right[i]))
    switch = edge(term(-1, -1), right[0])
    return colors, edges, switch, right


def check_circuits():
    def choices(k):
        # False, a conjunction (including copies), or a disjunction.
        return ([[]] + [[(i, j)] for i in range(k) for j in range(i, k)] +
                [[(i, i), (j, j)] for i, j in combinations(range(k), 2)])

    for program in product(*(choices(i) for i in (1, 2, 3))):
        truth = [True]
        for terms in program:
            truth.append(any(truth[x] and truth[y] for x, y in terms))
        c, g, switch, right = circuit(program)
        new = g | {switch}
        assert switch not in g
        assert not any(edge(i, z) in new and edge(j, z) in new
                       for i, j in new for z in range(len(c)))
        for t in probes(3):
            a, b = core(c, g, t), core(c, new, t)
            assert (a != b) == (truth[-1] and t == (1, 1, 2))
            if t == (1, 1, 2):
                assert not set(right) & a
                assert [x in b for x in right] == [truth[-1] and y for y in truth]


if __name__ == '__main__':
    check_flag()
    check_circuits()
    check_core()
    check_probe()
    check_cone()
    print('PASS. 9 flag streams, 100 circuits, 64 directed graphs, 4096 partial-switch graphs, 4 double-layer hosts.')
