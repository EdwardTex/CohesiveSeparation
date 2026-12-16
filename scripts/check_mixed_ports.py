"""Differential tests for port covers, mixed reductions and two-core histories."""
from collections import Counter
from itertools import combinations, product
from random import Random

from mixed_ports import Matrix, Cover, Global, Members, port_rule
from mixed_wires import Feedback
from type_kernel import Template, adjacency, peel
from port_states import Rule, Graph
from two_core_stream import Detector, Hull, EligibleHull, initial
from quota_flow import Quotas

rng = Random(741831)
stats = Counter()


def check_switch(s, a, b):
    for bits in product((0, 1), repeat=2):
        f = Feedback(s, a, b)
        output = f.gate()
        root, edit = f.switch(output)
        leaves = [f.gate(), f.gate()]
        for x, bit in zip(leaves, bits):
            if bit:
                f.wire(x, root)
        if f.branch:
            f.fork(output, *leaves, f.branch)
        else:
            for x in leaves:
                f.wire(output, x)
        assert f.peel() == f.permanent, (s.k, a, b, f.mode)
        f.activate(edit)
        new = f.peel()
        assert (new != f.permanent) == (root in new) == (all(bits) if f.branch else any(bits))
        stats[f.mode] += 1

    f = Feedback(s, a, b)
    root = f.gate()
    cols = [f.switch(root) for _ in range(2)]
    rows = [f.switch(cols[1-j][0]) for j in range(2)]
    for x, _ in rows:
        f.wire(root, x)
    assert f.peel() == f.permanent
    for j, (_, edit) in enumerate((rows[0], cols[0], cols[1])):
        f.activate(edit)
        assert (f.peel() != f.permanent) == (j == 2)
    stats['matrix'] += 1


def history(s, member):
    t = s.member_hi if member else s.global_cut
    labels = list(s.types)*max(4, t+2)
    pairs = [(x, y) for x, y in combinations(range(len(labels)), 2)
             if labels[y] in s.nb[labels[x]]]
    if not pairs:
        return
    density = rng.choice([.15, .4, .7, 1.0])
    edges = {p for p in pairs if rng.random() < density}
    if t:
        u, v = rng.choice(pairs)
        if rng.randrange(2):
            u, v = v, u
        peers = [x for x, i in enumerate(labels) if labels[u] == i and x != u][:t]
        same = adjacency(labels, edges)[u] | {v}
        edges = {p for p in edges if not set(p) & set(peers)}
        edges.update(tuple(sorted((x, y))) for x in peers for y in same)
        edges.discard(tuple(sorted((u, v))))
    adj = adjacency(labels, edges)
    index = (Members if member else Global)(s, labels, edges)
    live = peel(s, labels, adj)
    for _ in range(8):
        if member:
            assert {i for i in range(len(labels)) if index.query(i)} == live
        else:
            assert live == index.live
        moves = []
        for u, v in pairs:
            if v in adj[u]:
                continue
            for x, y in ((u, v), (v, u)):
                twins = [w for w, a in enumerate(labels) if a == labels[x] and adj[w] == adj[x] | {y}]
                if len(twins) >= t:
                    moves.append((x, y, rng.choice(twins) if twins else None))
        if not moves:
            break
        x, y, rep = rng.choice(moves)
        adj[x].add(y)
        adj[y].add(x)
        current = peel(s, labels, adj)
        ans = index.insert(x, y, rep)
        if member:
            assert {i for i in range(len(labels)) if index.query(i)} == current, (s.k, x, y)
            stats['member'] += 1
        else:
            assert ans == bool(current-live), (s.k, live, current, t, x, y)
            stats['hit' if ans else 'negative'] += 1
        live = current


def classification(k, wire=False):
    s = Matrix(k)
    assert s.global_cut <= s.member_hi
    if s.member_hi != s.member_lo:
        assert s.tree and s.member_lo == 1 and s.member_hi == 2
        assert s.classify(1)[6] is None
    if s.used:
        assert s.static == port_rule(k).classify(), k
    if not any(k[i][j] and k[j][i] for i in s.types for j in s.types):
        q = Quotas(k)
        for t in range(4):
            a, b, c, d, e = q.classify(t)
            assert s.classify(t) == (a, a, a, b, c, d, e)
    if len(k) >= 3 and len(s.blocks) == 1 and not s.blocks[0].mixed:
        m = Template(k)
        assert (s.global_cut, s.member_hi) == (m.cut, m.member)
    for i in s.types:
        if wire and s.at[i].mixed:
            for j in s.need[i]:
                check_switch(s, i, j)
    history(s, True)
    history(s, False)
    stats['tables'] += 1


def lift(r, col):
    c = Cover(r)
    s = c.model
    assert s.static == r.classify()
    assert all(c.move(r.rev[i], c.move(i, z)) == z for i in c.shift for z in c.sheets)
    labels = c.labels(col)
    for _ in range(10):
        g = Graph(r)
        for a in col:
            g.vertex(a)
        x, rep, y = 0, 1, 2
        assert col[x] == col[rep]
        ports = [i for i in c.shift if (r.src[i], r.dst[i]) == (col[x], col[y])]
        if not ports:
            continue
        p = rng.choice(ports)
        g.join(rep, p, y)
        for u, v in combinations(range(len(col)), 2):
            if v <= 2 or u == rep or rng.randrange(3) == 0:
                continue
            opts = [i for i in c.shift if (r.src[i], r.dst[i]) == (col[u], col[v])]
            if opts:
                i = rng.choice(opts)
                g.join(u, i, v)
                if u == x:
                    g.join(rep, i, v)
        edges = [e for u in range(len(col)) for v, i in g.adj[u].items()
                 if v > u for e in c.copies(u, i, v)]
        adj = adjacency(labels, edges)
        old = peel(s, labels, adj)
        assert old == {c.vertex(u, z) for u in g.peel() for z in c.sheets}
        g.join(x, p, y)
        before = old
        for z, (u, v) in enumerate(c.copies(x, p, y)):
            adj[u].add(v)
            adj[v].add(u)
            assert adj[u] == adj[c.vertex(rep, z)]
            after = peel(s, labels, adj)
            assert before <= after
            before = after
            stats['substeps'] += 1
        assert after == {c.vertex(u, z) for u in g.peel() for z in c.sheets}
        # The converse direction simply forgets the sheet and restores port names.
        h = Graph(r)
        for a in col:
            for z in c.sheets:
                h.vertex(a)
        for u, row in enumerate(adj):
            for v in row:
                if u < v:
                    h.join(u, c.decode[labels[u], labels[v]], v)
        assert h.peel() == after


def pair():
    n = 5
    pairs = list(combinations(range(n), 2))
    for mask in product((0, 1), repeat=len(pairs)):
        edges = {p for p, b in zip(pairs, mask) if b}
        adj, old = initial(n, edges)
        for u, v in set(pairs) - edges:
            _, new = initial(n, edges | {(u, v)})
            assert Detector(n, edges).insert(u, v) == bool(new - old)
            stats['cycle'] += 1
            for x, y in ((u, v), (v, u)):
                for r in range(n):
                    if adj[x] | {y} == adj[r]:
                        h = Hull(n, edges)
                        h.insert(x, y, r)
                        assert new == {z for z in range(n) if h.query(z)}
                        stats['hull'] += 1
    for _ in range(180):
        n = 16
        edges = {(i, rng.randrange(i)) for i in range(1, n) if rng.random() < .78}
        h = Hull(n, edges)
        for _ in range(20):
            moves = [(u, next(iter(adj - h.adj[u])), v) for u in range(n)
                     for v, adj in enumerate(h.adj) if u not in adj and h.adj[u] < adj
                     and len(adj) == len(h.adj[u])+1]
            if not moves:
                break
            x, y, r = rng.choice(moves)
            h.insert(x, y, r)
            edges.add((x, y))
            assert initial(n, edges)[1] == {i for i in range(n) if h.query(i)}
            stats['stream'] += 1


def eligible_history():
    for _ in range(300):
        n = 30
        adj = [set() for i in range(n)]
        def link(i, j):
            adj[i].add(j)
            adj[j].add(i)

        for i in range(1, 12):
            if rng.randrange(5):
                link(i, rng.randrange(i))
        for i in range(rng.randrange(4)):
            link(*rng.sample(range(12), 2))

        def edges():
            return [(x, y) for x in range(n) for y in adj[x] if x < y]
        h = EligibleHull(n, edges())
        size = 12
        for _ in range(25):
            pairs = [(u, next(iter(adj[v]-adj[u]))) for u in range(size)
                     for v in range(size) if u not in adj[v] and adj[u] < adj[v]
                     and len(adj[v]) == len(adj[u])+1]
            if size < n and (not pairs or rng.randrange(2)):
                r = rng.randrange(size)
                h.enable(size, r, list(adj[r])[:2])
                for v in adj[r]:
                    link(size, v)
                size += 1
            elif pairs:
                x, y = rng.choice(pairs)
                h.add(x, y, next(iter(adj[x]), None))
                link(x, y)
            else:
                break
            assert initial(n, edges())[1] == {i for i in range(n) if h.query(i)}
            stats['eligible'] += 1


def corners():
    # A fixed tree with an extra stem to a permanent square. The root is queried too.
    for marks in product(range(2), repeat=6):
        edges = {(i, (i-1)//2) for i in range(1, 6)} | {(0, 6), (6, 7), (7, 8), (8, 9), (9, 6)}
        for j in range(6):
            x = 10+3*j
            edges.update([(j, x), (x, x+1), (j, x+2)])
        h = Hull(28, edges)
        live = set()
        for j, flag in enumerate(marks):
            if flag:
                x = 10+3*j
                h.insert(x+2, x+1, x)
                i = j
                while i >= 0:
                    live.add(i)
                    i = (i-1)//2
            assert live == {v for v in range(6) if h.query(v)}
            stats['subtree'] += 1

    for p in range(2, 8):
        for at_b in (0, 1):
            s = Matrix([[0, p, 1], [1, 0, at_b], [0]*3])
            assert s.member_hi == s.member_lo == (p-1 if at_b else 1)
            for _ in range(22):
                history(s, True)
                history(s, False)
        # With one external outlet at b, a cell needs p-1 row copies and one column.
        s = Matrix([[0, p, 0], [1, 0, 1], [0]*3])
        assert (s.global_cut, s.member_hi) == (max(1, p//2), p-1)
        for entries in product(range(2), repeat=4):
            labels = [0]*4+[1]*(2*p)+[2]
            sink = len(labels)-1
            x = [4, 4+p-1]
            col = [sink-2, sink-1]
            edges = {(u, sink) for u in range(4, sink) if u not in x}
            for i, bit in enumerate(entries):
                if bit:
                    first = x[i//2]
                    edges.update((i, z) for z in [*range(first, first+p-1), col[i%2]])
            adj = adjacency(labels, edges)
            for j, z in enumerate(x):
                adj[z].add(sink)
                adj[sink].add(z)
                assert all(adj[z] == adj[z+h] for h in range(1, p-1))
                live = peel(s, labels, adj)
                assert [u in live for u in col] == [any(entries[h:2*j+2:2]) for h in range(2)]
                stats['light'] += 1

    s = Matrix([[0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [1, 0, 0, 1, 0, 0],
                [0, 0, 0, 0, 5, 0], [0, 0, 0, 0, 0, 8], [0]*6])
    assert (s.static, s.global_cut, s.member_hi) == ('NL', 1, 8)
    assert s.classify(1)[2:5] == ('NL', 'AC0', 'NL')
    assert s.classify(8)[2:5] == ('NL', 'AC0', 'AC0')
    s = Matrix([[0, 2, 1], [2, 0, 0], [0]*3])
    assert s.classify(1) == ('L', 'L', 'L', 'AC0', 'L', True, None)
    assert s.classify(2)[1:5] == ('AC0',)*4
    s = Matrix([[0, 2, 1, 0], [2, 0, 0, 0], [0, 0, 0, 5], [0]*4])
    assert s.classify(2) == ('L', 'AC0', 'L', 'AC0', 'L', True, False)
    assert s.classify(5)[1:5] == ('AC0',)*4


def order_signals():
    """Remove the outgoing edge of j on an ordered path. Ask whether i precedes j."""
    for n in range(2, 10):
        for i, j in product(range(n), repeat=2):
            if i == j:
                continue
            path = {(v, n+v) for v in range(n-1) if v != j}
            path.update((v+1, n+v) for v in range(n-1) if v != j)
            # One high exit beyond the source pair. Enable a single A at the join.
            s = Matrix([[0, 2, 1, 0], [2, 0, 0, 0], [0, 0, 0, 5], [0]*4])
            u, v, gate, stable, ctrl, first = range(2*n-1, 2*n+5)
            labels = [0]*n + [1]*(n+1) + [0, 2, 2] + [3]*10
            edges = path | {(0, u), (i, v), (gate, u), (gate, v), (gate, ctrl)}
            edges.update((h, stable) for h in range(n))
            edges.update((stable, first+h) for h in range(5))
            edges.update((ctrl, first+h) for h in range(5, 9))
            old = peel(s, labels, adjacency(labels, edges))
            edges.add((ctrl, first+9))
            adj = adjacency(labels, edges)
            new = peel(s, labels, adj)
            assert old == {stable} | set(range(first, first+10))
            assert all(adj[first+h] == adj[first+9] for h in range(5, 9))
            assert ctrl in new and (gate in new) == (i < j)
            stats['downstream'] += 1

            # At one peer a second contact from the permanent square makes
            # the raw global and designated answers read the complement.
            s = Matrix([[0, 2], [2, 0]])
            x, rep, a, b, c, d, y, z = range(2*n-1, 2*n+7)
            labels = [0]*n + [1]*(n-1) + [0]*3 + [1]*5
            edges = path | {(x, b), (x, c), (rep, b), (rep, c), (rep, y),
                            (i, y), (0, d), (0, z), (a, d), (a, z)}
            old = peel(s, labels, adjacency(labels, edges))
            edges.add((x, y))
            adj = adjacency(labels, edges)
            new = peel(s, labels, adj)
            assert adj[x] == adj[rep]
            assert bool(new-old) == (y in new-old) == (i > j)
            stats['raw_pair'] += 1


def main():
    for vals in product(range(3), repeat=6):
        it = iter(vals)
        classification([[next(it) if i != j else 0 for j in range(3)] for i in range(3)], True)
    for p, q in product((1, 2, 4), repeat=2):
        classification([[0, 1, 0, 1, 0, 3], [0, 0, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0],
                        [p, 0, 0, 0, q, 3], [0, 0, 0, 1, 0, q], [0]*6], True)
    for _ in range(500):
        n = rng.randrange(2, 8)
        k = [[rng.choice([0, 0, 0, 0, 0, 1, 1, 2, 3]) if i != j else 0
              for j in range(n)] for i in range(n)]
        classification(k, _ < 60)
    for k in product(range(3), repeat=3):
        lift(Rule([0]*3, [1, 0, 2], k), [0]*6)
        lift(Rule([0, 1, 1, 0], [1, 0, 3, 2], [*k, 1]), [0, 0, 1, 1, 1, 0])
    pair()
    eligible_history()
    corners()
    order_signals()
    print('PASS. Mixed ports and two-core streams', dict(stats))


if __name__ == '__main__':
    main()
