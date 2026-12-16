"""Independent static, history, circuit, threshold and enumeration tests."""
from collections import Counter
from itertools import combinations, product
from random import Random

from type_kernel import Template, Negative, adjacency, peel, cliques, positions
from star_quotas import Star
from port_states import Rule
from kernel_wires import Wires

stats = Counter()
rng = Random(294813)


def template(n, arcs):
    k = [[0]*n for _ in range(n)]
    for a, b, p, q in arcs:
        k[a][b], k[b][a] = p, q
    return Template(k)


def classification(s):
    r = Rule.matrix(s.k)
    assert r.classify() == s.kind, s.k
    assert s.cut <= s.member
    if len(s.core) >= 3 and any(len(s.nb[i] & s.core) != 2 for i in s.core):
        c, = r.cycles
        assert c == {i for i in r.ports if r.k[i] and r.src[i] in s.core and r.dst[i] in s.core}
    if not s.core and s.cut:
        t = s.cut - 1
        if t == 0:
            # A non-star or a star with a returning end.
            assert not any(len(s.nb[i]) == len(s.k)-1 and all(s.k[j][i] == 1
                           for j in s.nb[i]) for i in s.types)
        else:
            high = [(a, b) for a in s.types for b in s.nb[a] if s.k[a][b] > t]
            assert high
            v, _ = high[0]
            if all(a == v for a, _ in high) and all(s.k[i][p] == 1
                    for i, p in s.orient({v}).items() if i != v):
                assert any(len(s.nb[b]) > 1 for _, b in high)
                moving = [b for _, b in high if len(s.nb[b]) > 1]
                assert len(moving) > 1 or s.k[v][moving[0]] >= 2*(t+1)
    stats['tables'] += 1


def circuits(s):
    if len(s.core) < 3:
        return
    for bits in product((0, 1), repeat=2):
        w = Wires(s)
        out, sw = w.logic(bits)
        assert w.peel() == w.permanent, (s.k, w.mode)
        w.open_switch(sw)
        live = w.peel()
        assert (live != w.permanent) == (out in live) == (all(bits) if w.branch else any(bits)), (
            s.k, w.mode, bits, w.branch)
        stats[w.mode] += 1
    w = Wires(s)
    sockets = w.matrix([[0, 1], [1, 0]])
    assert w.peel() == w.permanent
    for i in (0, 2, 3):
        w.open_switch(sockets[i])
        assert (w.peel() != w.permanent) == (i == 3), (s.k, w.mode, i)
    stats['matrix'] += 1


def verify(g):
    now = peel(g.s, g.labels, g.row)
    assert now == g.live
    if g.s.cut == g.s.member:
        return
    ref = Negative(g.s, g.labels, ((i, j) for i, xs in enumerate(g.row) for j in xs if i < j))
    for x, i in enumerate(g.labels):
        assert ref.ready(x) == g.ready(x), (g.s.k, x)
        if g.track(i) and g.ready(x):
            for j in g.s.nb[i] & g.s.core:
                a, b = g.lists[x].get(j, []), ref.lists[x].get(j, [])
                assert len(set(a)) == len(b)
                assert all(y in g.row[x] and g.labels[y] == j and g.ready(y) for y in a)
    if g.batch:
        h, z = g.batch, ref.batch
        assert h.hits == z.hits and h.dead == z.dead
        for x in h.base:
            raw = {y for y in g.row[x] if g.labels[y] == g.s.batch and g.ready(y)}
            assert h.near(x) <= raw and len(h.near(x)) == min(h.p, len(raw))
        for y, c in enumerate(g.labels):
            if c == g.s.batch and g.ready(y):
                a = g.row[y] & h.dead
                assert h.arg[y] in a if a else h.arg[y] is None
        for x in h.dead:
            near = h.near(x)
            assert near == z.near(x)
            assert sum(h.score[y] >= len(near) for y in near) >= min(g.s.cut+1, len(near))


def run(g, x, y, rep):
    before = g.live
    ans = g.insert(x, y, rep)
    assert ans == bool(peel(g.s, g.labels, g.row) - before), (g.s.k, x, y, rep)
    stats['yes' if ans else 'no'] += 1
    verify(g)


def history(s, copies=4):
    labels = list(s.types)*copies
    pairs = [(x, y) for x, y in combinations(range(len(labels)), 2)
             if labels[y] in s.nb[labels[x]]]
    # A blow-up of a missing incidence with many ready or unready peers.
    t = s.cut
    prob = rng.choice([.2, .5, .8, 1])
    edges = {p for p in pairs if rng.random() < prob}
    if t:
        v, w = rng.choice(pairs)
        if rng.randrange(2):
            v, w = w, v
        peers = [x for x in range(len(labels)) if labels[x] == labels[v] and x != v][:t]
        row = adjacency(labels, edges)[v] | {w}
        edges = {p for p in edges if not set(p) & set(peers)}
        edges.update(tuple(sorted((x, y))) for x in peers for y in row)
        edges.discard(tuple(sorted((v, w))))
    g = Negative(s, labels, edges)
    for _ in range(8):
        moves = []
        for i, j in pairs:
            if j in g.row[i]:
                continue
            for x, y in ((i, j), (j, i)):
                same = [z for z, a in enumerate(labels)
                        if a == labels[x] and g.row[z] == g.row[x] | {y}]
                if len(same) >= t:
                    moves.append((x, y, rng.choice(same) if same else None))
        if not moves:
            break
        run(g, *rng.choice(moves))


def enumeration(s):
    labels = list(s.types)*2
    pairs = [(x, y) for x, y in combinations(range(len(labels)), 2)
             if labels[y] in s.nb[labels[x]]]
    slots = positions(s)
    for _ in range(8):
        edit = rng.choice(pairs)
        old = {e for e in pairs if e != edit and rng.random() < .85}
        before, after = (adjacency(labels, e) for e in (old, old | {edit}))
        a, b = (set(cliques(s, labels, g)) for g in (before, after))
        delta = list(cliques(s, labels, after, edit))
        assert set(delta) == b-a and len(delta) == len(b-a)
        assert {z for row in b for z in row} == peel(s, labels, after)
        if len(slots) <= 10:
            brute = {row for row in product(*[(i, i+len(s.k)) for _, i in slots])
                     if all(row[j] in after[row[p]] for j, (p, _) in enumerate(slots) if j)
                     and all(row[j] != row[l] for j, l in combinations(range(len(slots)), 2)
                             if slots[j] == slots[l])}
            assert b == brute
        for row in delta:
            if sum({row[p], row[j]} == set(edit) for j, (p, _) in enumerate(slots) if j) > 1:
                stats['repeated'] += 1
        stats['delta'] += 1


def batches():
    # 0 needs p ready 1s and a 2. A 1 needs a 3. Both sides can enter later.
    for p in range(2, 10):
        s = template(4, [(0, 1, p, 1), (0, 2, 1, 1), (1, 3, 1, 1)])
        t = s.cut
        assert t == p//2
        for order in range(2):
            labels = [0]*(t+1)+[1]*(t+1)+[2, 3]
            y, a, b = t+1, 2*t+2, 2*t+3
            edges = [(i, j) for i in range(y) for j in range(y, a)]
            edges += [(i, a) for i in range(1, y)] + [(j, b) for j in range(y+1, a)]
            g = Negative(s, labels, edges)
            for move in [(0, a, 1), (y, b, y+1)][::1-2*order]:
                run(g, *move)
            stats['two_sides'] += 1



def late():
    s = template(4, [(0, 1, 3, 1), (0, 2, 6, 1), (1, 3, 1, 1)])
    assert s.cut == 1 and s.member == 6
    for n in (1, 4, 25, 100):
        # Row 0 can be saturated but ineligible. Column 2 has n older links.
        labels = [0, 0] + [1]*(n+3) + [2]*6 + [3]
        light, last = n+5, n+11
        edges = [(1, 3), (1, light), (2, last), (3, last), (1, 4)]
        edges += [(0, i) for i in range(2, light)]
        g = Negative(s, labels, edges)
        for y in range(5, light):
            run(g, y, last, 2)
        assert len(g.batch.links[2]) == n
        # The marked column now touches row 1. Its older links must be skipped.
        run(g, 2, 1, 3)
        for z in range(light+1, last):
            run(g, z, 1, light)
        assert 1 in g.batch.dead and g.batch.near(1) == {2, 3}
        run(g, 4, last, 2)
        assert 1 in g.live
        stats['late'] += 1


def crossed():
    # Two moving child types can independently reach the same cell.
    for p, q in product(range(2, 5), repeat=2):
        s = template(5, [(0, 1, p, 1), (0, 2, q, 1), (1, 3, 1, 1), (2, 4, 1, 1)])
        assert s.cut == min(p, q) or s.cut == max(p, q)//2
        labels = [0, 0]+[1]*p+[2]*(2*q)+[3, 4]
        edges = [(x, z) for x in (0, 1) for z in range(2, 2+p)]
        y, last = p+2, len(labels)-1
        edges += [(x, z) for x in (0, 1) for z in range(y+x*q, y+(x+1)*q)]
        edges += [(z, last-1) for z in range(3, y)]
        edges += [(z, last) for z in range(y, last-1) if (z-y) % q]
        adj = adjacency(labels, edges)
        assert not peel(s, labels, adj)
        for z, target, answer in ((2, last-1, False), (y, last, True)):
            adj[z].add(target)
            adj[target].add(z)
            assert adj[z] == adj[z+1]
            assert bool(peel(s, labels, adj)) == answer
        stats['cross'] += 1



def double_stars():
    # Independent closed form for two centres with ordinary outer leaves.
    for p, q, a, b in product(range(1, 9), repeat=4):
        s = template(4, [(0, 1, p, q), (0, 2, a, 1), (1, 3, b, 1)])
        if p == q == 1:
            cut = min(a, b)
        elif q == 1:
            cut = max(b, p//2)
        elif p == 1:
            cut = max(a, q//2)
        else:
            cut = max(a, b, p-1, q-1)
        assert s.cut == cut and s.member == max(p, q, a, b)
        stats['double'] += 1


def main():
    double_stars()
    late()
    crossed()
    for d in range(2, 5):
        for v in product(range(1, 4), repeat=2*d):
            q = Star(v[:d], v[d:])
            s = template(d+1, [(0, i+1, q.a[i], q.b[i]) for i in range(d)])
            assert (s.kind, s.cut, s.member) == (q.kind, q.global_cut, q.member_cut)
            classification(s)
    for v in product(range(1, 4), repeat=6):
        s = template(4, [(i, i+1, v[2*i], v[2*i+1]) for i in range(3)])
        classification(s)
        history(s)
        if not s.core and len(positions(s)) <= 10:
            enumeration(s)
        if len(s.core) >= 3 and rng.randrange(6) == 0:
            circuits(s)
    for _ in range(1400):
        n = rng.randrange(3, 9)
        arcs = []
        for i in range(1, n):
            first = rng.randrange(i)
            for j in range(i):
                if first == j or rng.randrange(12) == 0:
                    arcs.append((i, j, *rng.choices([1, 2, 3, 4], weights=[7, 3, 1, 1], k=2)))
        s = template(n, arcs)
        classification(s)
        circuits(s)
        history(s, 5)
    for n in (3, 4, 5):
        for p in (1, 2, 3):
            circuits(template(n, [(i, (i+1)%n, p if not i else 1, 1) for i in range(n)]))
    # A physical edge can occur twice beyond two different parent positions.
    enumeration(template(4, [(0, 1, 2, 1), (1, 2, 1, 1), (2, 3, 1, 1)]))
    batches()
    assert all(stats[k] for k in ('repeated', 'ring', 'block', 'arm', 'last'))
    print('PASS. Type kernels', dict(stats))


if __name__ == '__main__':
    main()
