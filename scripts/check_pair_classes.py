"""Test type classification against physical record peeling."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from random import Random

from pair_classes import classify, compressed, core, frozen_class, one_peer, predictions, project
from rooted import expand
from time_keys import typed_ports


def edge(a, b, t):
    return (min(a, b), max(a, b), t)


def rows(g, table):
    pairs = defaultdict(list)
    high = defaultdict(set)
    for e in g:
        a, b, _ = e
        pairs[a, b].append(e)
        high[a].add(b)
    for a, b in pairs:
        for c in high[a] & high[b]:
            for tri in product(pairs[a, b], pairs[a, c], pairs[b, c]):
                ends = table.get(tuple(e[2] for e in tri), ())
                if ends:
                    yield tri, [(tri[i], (c, b, a)[i]) for i in ends]


def peel(g, ts, dedup=True):
    live = set(g)
    while True:
        scores = defaultdict(set)
        for tri, takes in ts:
            if all(e in live for e in tri):
                for e, k in takes:
                    scores[e].add(k if dedup else tri)
        nxt = {e for e in live if len(scores[e]) >= 2}
        if nxt == live:
            return live
        live = nxt


def orbit_table(n, code):
    rowspec = []
    for types in combinations_with_replacement(range(n), 3):
        take = set()
        for c in sorted(set(types)):
            if code & 1:
                take.update(i for i, t in enumerate(types) if t == c)
            code >>= 1
        rowspec.append((types, take))
    assert not code
    return expand(2, 3, rowspec)


def test_classifications():
    # The three successive rules on the bilingual homepages.
    rules = [((0, 0, 0), range(3))]
    for extra, expected in [
        ([], 'L'),
        ([((0, 0, 1), range(3)), ((1, 1, 1), range(3))], 'NL'),
        ([((0, 1, 1), {0})], 'P'),
    ]:
        rules.extend(extra)
        table = expand(2, 3, rules)
        assert frozen_class(table, range(2)) == expected
        assert predictions(table, 0) == ('P',)*4
        assert predictions(table, 1) == (expected, 'P', 'P', 'P')
        assert predictions(table, 2) == ('AC0', 'AC0', expected, expected)

    # Agreement with the earlier, fully symmetric compatibility criterion.
    from time_keys import classify as symmetric_fork
    types = range(3)
    patterns = list(combinations_with_replacement(types, 3))
    for mask in range(1 << len(patterns)):
        selected = {row for i, row in enumerate(patterns) if mask >> i & 1}
        table = expand(2, 3, [(row, range(3)) for row in selected])
        q = 'NL' if symmetric_fork(types, selected) else 'L'
        assert one_peer(table) == (q if selected else 'empty')
        trivial = not selected or len(selected) == len(patterns)
        assert frozen_class(table, types) == ('always no' if trivial else q)


def projected_trials():
    rng = Random(570)
    count = 0
    hist = Counter()
    for n, indices in [(2, range(64)), (3, rng.sample(range(1 << 18), 1024))]:
        for code in indices:
            t = orbit_table(n, code)
            kind = one_peer(t)
            if n == 2:
                hist[kind] += 1
            if kind == 'P':
                continue
            for _ in range(12):
                g = set()
                for i, a in product(range(2, 7), range(n)):
                    if rng.random() < 0.45:
                        g.update({(0, i, a), (1, i, a)})
                if not g:
                    continue
                edit = rng.choice(sorted(e for e in g if e[0] == 0))
                for (i, j), a in product(combinations(range(2, 7), 2), range(n)):
                    if rng.random() < 0.4:
                        g.add((i, j, a))
                ts = list(rows(g, t))
                for dedup in (True, False):
                    old = peel(g-{edit}, ts, dedup)
                    post = peel(g, ts, dedup)
                    assert project(g-{edit}, edit, old, t, dedup=dedup) == bool(post-old-{edit})
                    count += 1
    assert hist == {"empty": 7, "L": 26, "NL": 7, "P": 24}
    print("Binary table counts", dict(hist))
    return count


def test_last_step():
    # a is dominated by b on the recursive edges. Only a has a fixed key.
    s, a, b, leaf = (0, 0), (1, 0), (1, 1), (2, 0)
    adj = {s: {a, b}, a: {s}, b: {s, leaf}, leaf: {b}}
    marks = {s: {4}, a: {3}, b: set(), leaf: set()}
    assert compressed(adj, marks) == core(adj, marks) == {s, a}
    marks[a] = {0}   # same key as the predecessor, no additional support
    assert compressed(adj, marks) == core(adj, marks) == set()


class Physical:
    def __init__(self, g=None):
        self.g = set() if g is None else set(g)
        self.serial = max((v for e in self.g for v in e[:2]), default=1) + 1
        self.always = set()

    def fresh(self):
        self.serial += 1
        return self.serial-1

    def protect(self, e):
        # A same-type K(2,2,2), glued along e only.
        u, v, t = e
        parts = [(u, self.fresh()), (v, self.fresh()), (self.fresh(), self.fresh())]
        for x, y in combinations(parts, 2):
            self.always.update(edge(a, b, t) for a, b in product(x, y))
        self.g.update(self.always)

    def copy(self, x):
        for source in (self.g, self.always):
            source.update(edge(1, v, t) for u, v, t in list(source) if u == x)

    def check(self, table, edit, probe, hit, frozen=False):
        g = self.g
        assert {(i, a) for u, i, a in g if u == 0} == {(i, a) for u, i, a in g if u == 1}
        ts = list(rows(g, table))
        old, post = peel(g-{edit}, ts), peel(g, ts)
        assert old == self.always
        assert (probe in post-old) == hit == bool(post-old-{edit})
        if one_peer(table) != "P":
            assert project(g-{edit}, edit, old, table) == hit
        # Count changed maximal vertex sets on the type-erased graph.
        pairs = {e[:2] for e in g}
        assert ({e[:2] for e in g-{edit}} == pairs) == frozen
        def neighbors(v):
            return {i if v == j else j for i, j in pairs if v in (i, j)}
        u, v = edit[:2]
        common = neighbors(u) & neighbors(v)
        assert len(common) == 2
        assert all(tuple(sorted(uv)) not in pairs for uv in combinations(common, 2))
        for w in common:
            assert (neighbors(u) & neighbors(w)) - {v}
            assert (neighbors(v) & neighbors(w)) - {u}


def fork_trials(frozen=False):
    # No fully receiving pattern in the recursive component {0,1,2}.
    partial = [((0, 1, 3), [0, 1]), ((0, 2, 3), [0, 1]),
               ((1, 1, 3), [0, 1]), ((2, 2, 3), [0, 1]), ((3, 3, 3), [0, 1, 2])]
    t = expand(2, 3, partial)
    assert predictions(t, 1) == ("NL", "P", "P", "P")
    assert predictions(t, 2) == ("AC0", "AC0", "P", "P")
    assert one_peer(t, repeat=False) == one_peer(t, dedup=False) == "L"
    fork = next(f for f in classify(t)[4] if f[0] == 0 and f[1] == (1, 2))
    n = 6
    total = 0
    for mask in range(1 << 6):
        arcs = [e for i, e in enumerate([(0, 1), (0, 2), (1, 2), (1, 3), (2, 4), (3, 4)])
                if mask >> i & 1]
        reach = {0}
        for u, v in arcs:
            if u in reach:
                reach.add(v)
        # A fresh source with one outgoing arc fixes the birth budget even on empty inputs.
        arcs = [(0, 1)] + [(i+1, j+1) for i, j in arcs]
        g, _, source = typed_ports(n, arcs, fork)
        h = Physical({e[:3] for e in g})
        root_label, other = 0, 1
        if frozen:
            # Start directly on the first departure slot. The alternate
            # type cannot use the selective port-to-private edge.
            h.g = {e for e in h.g if 2 not in e[:2]}
            root_label, other = 1, 0
            source = (0, n+2, root_label)
            h.g.update({(0, n+2, 2), (1, n+2, 2)})
        for e in sorted(h.g):
            if e[0] >= 2:
                h.protect(e)
        for root, partner in ((source[1], other), (2+n-1, 1)):
            v = h.fresh()
            h.g.add(edge(root, v, partner))
            h.protect(edge(0, v, 3))
        h.copy(0)
        assert max(Counter(e[:2] for e in h.g).values()) <= 2
        h.check(t, source[:3], (1, source[1], root_label), 4 in reach, frozen)
        total += 1
    return total


def mixed_cycle(bits, frozen=False):
    # The strict graph 0 -> 1 is acyclic. Full reception on 001
    # lets dependency return to 0, so two-way edges matter.
    t = expand(2, 3, [((0, 0, 1), range(3)), ((0, 1, 1), [0]),
                      ((0, 0, 0), range(3)), ((1, 1, 1), range(3))])
    assert predictions(t, 1) == ("P",)*4
    h = Physical()

    def gate(pad=True):
        a, b = h.fresh(), h.fresh()
        h.g.add((a, b, 1))
        if pad:
            v = h.fresh()
            for u in (a, b):
                h.protect(edge(u, v, 1))
        return a, b

    def wire(start, end, switch=False):
        seq = start + tuple(h.fresh() for _ in range(3)) + end
        for i in range(len(seq)-2):
            a, b, c = seq[i:i+3]
            x = 0 if switch and not i else h.fresh()
            h.g.update([edge(b, c, 1), edge(b, x, 0)])
            h.protect(edge(a, x, 0))
            if switch and frozen and not i:
                # Mirror the mutual step, blocking type 1 on both sides.
                d, e = h.fresh(), h.fresh()
                h.g.update({edge(x, b, 1), edge(x, d, 1), edge(x, e, 0)})
                h.protect(edge(b, d, 0))
                h.protect(edge(d, e, 0))
                h.protect(edge(c, x, 1))
                # The next strict target must share e, not b.
                h.g.remove(edge(b, c, 1))
                h.g.add(edge(e, c, 1))
                seq = seq[:1] + (e,) + seq[2:]
            else:
                h.protect(edge(c, x, 1))
            if i:
                v = h.fresh()
                for u in (a, b):
                    h.protect(edge(u, v, 1))

    control, out, first, second = gate(False), gate(False), gate(), gate()
    wire(control, out, True)
    for g, bit in zip((first, second), bits):
        wire(out, g)
        if bit:
            wire(g, control)
    h.copy(0)
    assert len(h.g) == len({e[:2] for e in h.g}) + 2*int(frozen)
    h.check(t, edge(0, control[1], 0), (*out, 1), all(bits), frozen)


def only_strict():
    # The edited record has a permanent witness. Its old substitute
    # cannot supply the upstream edge on the first triangle.
    from rooted import Host
    table = expand(2, 3, [((0, 1, 1), {0}), ((1, 0, 0), {0})])
    assert one_peer(table) == 'P'
    for hit in (False, True):
        host = Host(2, 3, 2, 'minority')
        host.serial = 2
        a, b = [host.put(host.fresh(2), 0) for _ in range(2)]
        host.pad(a, 1)
        host.pad(b, 1)
        edit = host.wire(a, b, 'two', 1)
        if hit:
            host.wire(b, a)
        x = max(edit)
        logical = set(host.types)-host.reserved
        host.guards()
        def mapped(e):
            i, j = e
            return edge(0 if i == x else i, 0 if j == x else j, host.types[e])
        h = Physical({mapped(e) for e in host.types})
        h.always = {mapped(e) for e in host.types if e not in logical}
        z = mapped(edit)
        h.g.add((*z[:2], 1-z[2]))
        h.copy(0)
        ts = list(rows(h.g, table))
        old = peel(h.g-{z}, ts)
        new = peel(h.g, ts)
        assert old == h.always
        assert bool(new-old-{z}) == hit == (mapped(a) in new)
        assert {e[:2] for e in h.g} == {e[:2] for e in h.g-{z}}


def frozen_forest():
    universal = orbit_table(2, 63)
    t = expand(2, 3, [((0, 0, 0), {0, 1, 2}), ((0, 0, 1), {2})])
    assert frozen_class(t, (0, 1)) == 'L'
    assert frozen_class(universal, (0, 1)) == "always no"
    for hit in (False, True):
        g = {(a, v, 0) for a in (0, 1) for v in range(2, 6)}
        g.update({(0, 2, 1), (1, 2, 1), (2, 3, 0), (2, 5, 0), (3, 4, 0)})
        if hit:
            g.add((4, 5, 0))
        edit = (0, 2, 0)
        for rules, changed in [(t, hit), (universal, False)]:
            ts = list(rows(g, rules))
            old, post = peel(g-{edit}, ts), peel(g, ts)
            assert bool(post-old-{edit}) == changed == project(g-{edit}, edit, old, rules)



if __name__ == '__main__':
    test_classifications()
    print('PASS. three homepage rules and 1,024 symmetric tables')
    test_last_step()
    only_strict()
    frozen_forest()
    print("PASS. two strict switches and four frozen forest trials")
    print("PASS. terminal keys and", projected_trials(), "old-table tests")
    for bits in product((False, True), repeat=2):
        mixed_cycle(bits)
        mixed_cycle(bits, True)
    print("PASS. eight mixed feedback circuits and", fork_trials()+fork_trials(True), "physical fork networks")
