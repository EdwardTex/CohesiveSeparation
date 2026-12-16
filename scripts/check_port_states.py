"""Finite comparisons of weighted message semantics, cliques and feedback."""
from collections import Counter
from itertools import product, combinations
from random import Random

from port_states import Rule, Graph, Circuit, Stream
from mutual_support import graph, classify
from check_mutual_support import reachable
from quota_flow import Quotas


def host(r, labels, edges):
    g = Graph(r)
    for a in labels:
        g.vertex(a)
    for x, y, i in edges:
        g.join(x, i, y)
    live = g.peel()
    assert g.messages() == live
    if not r.cycles:
        online = Stream(r, labels)
        for u, v, i in edges:
            old = online.live.copy()
            promoted = online.insert(u, i, v)
            assert online.live == online.peel()
            assert promoted == bool(online.live - old)
        assert online.live == live
        assert live == {f[0] for a in set(labels) for f in g.cliques(a)}
    return g


def units():
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        for mask in product((0, 1), repeat=len(pairs)):
            h = graph(range(n), [p for p, z in zip(pairs, mask) if z])
            if any(not reachable(h, 0, a, set()) for a in h):
                continue
            r = Rule.matrix([[int(b in h[a]) for b in h] for a in h])
            assert r.classify() == classify(h)[0]
            assert all(list(r.switches(s)) for s in r.cycles)


def one_way(k):
    n = len(k)
    ports = list(product(range(n), repeat=2))
    r = Rule([v for p in ports for v in p], [i ^ 1 for i in range(2*n*n)],
             [v for a, b in ports for v in (k[a][b], 0)])
    q = Quotas(k)
    assert r.classify() == ('P' if q.branch else 'NL' if q.cyclic else 'AC0')


def gates(r, s, mode, sw, turn):
    for bits in product((False, True), repeat=2):
        i, j = sw[:2] if sw else turn
        g = Circuit(r, i, j)
        y = g.gate()
        root, (u, port, x), peers = g.control(y, sw)
        leaves = [g.gate(), g.gate()]
        for leaf, bit in zip(leaves, bits):
            if bit:
                g.wire(leaf, root)
        if mode:
            g.fork(y, *leaves, r.branch(s))
        else:
            for leaf in leaves:
                g.wire(y, leaf)
        assert g.peel() == g.permanent
        g.join(u, port, x)
        assert all(g.adj[x] == g.adj[w] for w in peers)
        assert len(peers) == (r.b-1 if sw else 0)
        new = g.peel()
        assert (new != g.permanent) == (root in new) == (all(bits) if mode else any(bits))


def matrix_stream(r, s, sw):
    # The same graph answers every prefix, with a different missing edge per switch.
    i, j = sw[:2] if sw else r.turns(s)[0]
    g = Circuit(r, i, j)
    root = g.gate()
    row = [g.gate() for _ in range(2)]
    cols = [g.control(root, sw) for _ in range(2)]
    for v, c in zip(row, cols):
        g.wire(v, c[0])
    rows = [g.control(v, sw) for v in row]
    for x, _, _ in rows:
        g.wire(root, x)
    assert g.peel() == g.permanent
    for t, (_, (u, port, x), peers) in enumerate((rows[0], cols[1], cols[0])):
        g.join(u, port, x)
        assert all(g.adj[x] == g.adj[w] for w in peers)
        live = g.peel()
        assert (live != g.permanent) == (root in live) == (t == 2)


def main():
    units()
    for a, b in product(range(5), repeat=2):
        r = Rule.matrix([[0, a], [b, 0]])
        assert r.classify() == ('AC0' if min(a, b) < 2 else 'L' if a == b == 2 else 'P')
    for q in range(5):
        assert Rule.matrix([[q]]).classify() == ('AC0' if q < 2 else 'L' if q == 2 else 'P')
    for i in range(4):
        r = Rule.matrix([[0, i, 0], [1, 0, 1], [0, 2, 0]])
        assert r.classify() == ('AC0' if i < 2 else 'NL' if i == 2 else 'P')
    stats = Counter()
    rng = Random(61028)
    # All four entries through two, including within-type ports.
    labels = [0, 0, 1, 1]
    for vals in product(range(3), repeat=4):
        k = [vals[:2], vals[2:]]
        one_way(k)
        r = Rule.matrix(k)
        pairs = list(combinations(range(4), 2))
        for mask in product((0, 1), repeat=6):
            host(r, labels, [(x, y, 2*labels[x]+labels[y])
                             for (x, y), z in zip(pairs, mask) if z])
            stats['small_hosts'] += 1
    # A same-port return must use a different physical vertex.
    for degree in (2, 3):
        r = Rule.matrix([[0, degree], [1, 0]])
        for cap in range(6):
            host(r, [0]+[1]*cap, [(0, i+1, 1) for i in range(cap)])
    # Directed ports, signs, simultaneous reversals, side switches, return forks.
    rules = [Rule([0, 0], rev, k)
             for rev in ((1, 0), (0, 1)) for k in product(range(1, 4), repeat=2)]
    rules.extend([Rule.matrix(k) for k in (
        [[0, 2, 0], [1, 0, 1], [0, 2, 0]],
        [[0, 3, 0], [1, 0, 1], [0, 2, 0]],
        [[0, 3, 0], [0, 0, 1], [1, 0, 0]],
        [[0, 1, 0, 3], [0, 0, 1, 0], [1, 0, 0, 0], [0, 0, 0, 0]],
        [[0, 2, 1], [1, 0, 1], [1, 1, 0]],
        [[0, 2, 1], [2, 0, 0], [0, 0, 0]])])
    for _ in range(80):
        k = [[rng.choice((0, 0, 1, 2, 3)) for _ in range(3)] for _ in range(3)]
        one_way(k)
        rules.append(Rule.matrix(k))
    for r in rules:
        stats[r.classify()] += 1
        for _ in range(8):
            labels = [a for a in r.out for _ in range(3)]
            edges = []
            for x, y in combinations(range(len(labels)), 2):
                allowed = [i for i in r.ports if (r.src[i], r.dst[i]) == (labels[x], labels[y])]
                if allowed and rng.random() < 0.65:
                    edges.append((x, y, rng.choice(allowed)))
            host(r, labels, edges)
        for s in r.cycles:
            if not r.turns(s):
                assert len(s) <= 2 and all(r.k[i] >= 2 for i in s)
                continue
            trials = [None]
            for q in (False, True):
                sw = next((w for w in r.switches(s) if bool(w[3]) == q), None)
                if sw:
                    trials.append(sw)
            for sw in trials:
                matrix_stream(r, s, sw)
                stats['histories'] += 1
                for mode in ([False, True] if r.branch(s) else [False]):
                    gates(r, s, mode, sw, r.turns(s)[0])
                    stats['truth_rows'] += 4
    print('PASS. Port rules, implicit cliques, physical wires and matrix prefixes', dict(stats))


if __name__ == '__main__':
    main()
