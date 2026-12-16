"""Check the small host projections with actual incidence and shared inputs."""
from collections import Counter, defaultdict
from itertools import combinations, count, product

from causes import edge
from check_causes import dnf
from check_probe_channels import edge_core, ring
from check_trace_budget import clique, peel
from check_uniform import simplices
from trace_budget import RankHost, regular


def touch(H, logic):
    # Only enumerate triangles touching test records. Protected records
    # have zero residual demand. No assumption on mixed witnesses here.
    star = defaultdict(set)
    for e in H:
        for x in e:
            star[x].add(e)
    seen = set()
    for e in logic:
        for a, b in combinations(e, 2):
            for f, g in product(star[a]-{e}, star[b]-{e}):
                if f & g and not e & f & g:
                    seen.add(frozenset((e, f, g)))
    return seen


def simultaneous(r):
    g = RankHost(r, r-1, 2, dnf(2, [1]), dnf(2, [2]), 2, [[1, 2]])
    full = g.snapshot(-1)
    x = g.root[0]
    y = [next(iter(e-set(g.root))) for e in g.keys]
    assert len(set().union(*g.bundles)) == 3
    # Two independently shifted intersection channels for AND and OR.
    add, logic, adjust, probes = set(), {}, {}, []

    def pad(a, b):
        f = frozenset([a, b, *g.fresh(r-2)])
        add.add(f)
        return f

    fixed = g.snapshot(0)
    amounts = [sum({x, v} <= e for e in fixed) for v in y]
    for j, terms in enumerate(([3], [1, 2])):
        cells, z, nodes, port = ring(g.ids, terms, x)
        h = next(g.ids)
        offset = 1+max(amounts)+j
        for a, b in cells:
            pad(a, b)
        pad(x, h)
        for a in nodes-{x}:
            f = pad(a, h)
            logic[f] = offset
            if a == port:
                probes.append(f)
        for a, b, c in zip(y, z, amounts):
            f = pad(x, b)
            logic[f] = offset
            adjust[f] = c
            u = next(g.ids)
            pad(u, x)
            pad(u, b)
            pad(a, b)

    all_i = touch(full | add, logic)
    all_s = list(simplices(full | add))
    assert not any(f & add for f in all_s)
    # Mixed triples consisting of two new records and an old record.
    mixed = [tr for tr in all_i if tr & full]
    assert all(len(tr & full) == 1 and len(tr & adjust.keys()) == 1 for tr in mixed)
    assert Counter(next(iter(tr & adjust.keys())) for tr in mixed) == {
        f: c+1 for f, c in adjust.items()}
    live = set(g.need) | g.permanent
    req = {**g.need, **{a: 0 for a in g.permanent}}
    assert not any(e <= live for e in add)
    before = {}
    for mask in range(4):
        H = g.snapshot(mask) | add
        c = peel(live, (f for f in H if f <= live), req)
        s = peel(H, (f for f in all_s if f <= H),
                 {e: 3 if e in g.logical else 0 for e in H}) & g.logical
        if not mask:
            c0, s0 = c, s
        assert (c0 != c) == bool(mask & 1)
        assert (s0 != s) == bool(mask & 2)
        assert clique(all_s, H, r, g.target) == bool(mask)
        for k in range(min(logic.values())+1, max(logic.values())+5):
            need = {e: max(0, k-logic[e]+adjust.get(e, 0)) if e in logic else 0 for e in H}
            kept = peel(H, (tr for tr in all_i if tr <= H), need) & logic.keys()
            if not mask:
                before[k] = kept
            assert before[k] <= kept
            truth = (mask == 3, bool(mask))
            expected = {z for z, b in zip(probes, truth) if k == logic[z]+3 and b}
            assert (kept-before[k]) & set(probes) == expected
            assert bool(kept-before[k]) == bool(expected)
    print('Rank', r, 'raw records', len(full | add), 'fixed pair counts', amounts,
          'incident triangles', len(all_i))


def temporal():
    # Two target inputs are adjacent in a date-zero clique. Each channel
    # reads only one of them, along with the same third auxiliary event.
    ids = count()
    x, a, b, u = [next(ids) for _ in range(4)]
    keys = [edge(x, v) for v in (a, b, u)]
    core = [x, a, b, next(ids), next(ids)]
    events = {edge(v, w): 0 for v, w in combinations(core, 2) if edge(v, w) not in keys}

    def box(day, k):
        left = [next(ids) for _ in range(k)]
        right = [next(ids) for _ in range(k)]
        events.update({(v, w): day for v, w in product(left, right)})

        def supply(v, cap, copies):
            for _ in range(copies):
                z = next(ids)
                events[v, z] = 0
                for w in right[:cap-1]:
                    events[w, z] = day
        return supply

    for v in (x, a, b, u):
        box(0, 6)(v, 6, 6)
    for day, (v, terms) in enumerate(((a, [3]), (b, [1, 2])), 1):
        k = 6+day
        cells, _, nodes, _ = ring(ids, terms, x, [v, u])
        events.update({edge(i, j): 0 for i, j in cells})
        add = box(day, k)
        for w in nodes:
            add(w, k, k if w == x else k-3)
        for w in (x, a, b, u):
            add(w, k-1, k-1)
    assert not set(keys) & events.keys()
    for radius, k in product(range(3), range(1, 10)):
        old = edge_core(events, radius, k)
        for m in range(1, 8):
            now = events | {e: 0 for i, e in enumerate(keys) if m >> i & 1}
            truth = (radius == 1 and k == 7 and m & 5 == 5 or
                     radius == 2 and k == 8 and bool(m & 6))
            assert (old != edge_core(now, radius, k) & events.keys()) == truth
    print('Temporal events:', len(events), 'all effective radii and quotas')


def directed():
    # Residual incoming requirements after removing supply rectangles.
    # The three true vertices form a clique, only one receives support.
    for both in (False, True):
        arcs = set(combinations(range(1, 4), 2))
        if both:
            arcs |= {(v, u) for u, v in arcs} | {(v, 0) for v in range(1, 4)}
        for j in range(1, 4):
            # Output requires both inputs and feedback, each input requires
            # a switch and the output. Give every wire three private vertices.
            req = {0: 0, j: 2, 4: 2, 5: 3}
            net = arcs.copy()
            ids = count(6)
            for a, b in ((5, j), (5, 4), (j, 5), (4, 5), (5, 5)):
                last = a
                for _ in range(3):
                    v = next(ids)
                    req[v] = 1
                    net.add((last, v))
                    last = v
                net.add((last, b))
            for m in range(16):
                now = net | {(0, i+1) for i in range(4) if m >> i & 1}
                live = set(req)
                while True:
                    indeg = Counter(b for a, b in now if a in live and b in live)
                    nxt = {v for v in live if indeg[v] >= req[v]}
                    if live == nxt:
                        break
                    live = nxt
                assert (live != {0}) == (5 in live) == bool(m & 8 and m >> (j-1) & 1)
    print('Directed projection: both orientations, all 96 masks and channel choices')


def saturation():
    # Expand the actual regular blocks. The center has no fixed raw edge,
    # four optional records and five permanently supplied incidences.
    for rank in (2, 3, 4):
        K = 7
        ids = count()
        roots = [next(ids) for _ in range(rank-1)]
        x = roots[0]
        keys = [frozenset([*roots, next(ids)]) for _ in range(4)]
        extra = {frozenset([x, *(next(ids) for _ in range(rank-1))])
                 for _ in range(K-2)}
        base = extra | set(regular(ids, rank, K-1, x))
        for v in sorted(set().union(*extra, *keys)-{x}):
            base.update(regular(ids, rank, K, v))
        V = set().union(*base)
        for k in range(1, K+2):
            for m in range(16):
                H = base | {e for i, e in enumerate(keys) if m >> i & 1}
                core = peel(V, H, {v: k for v in V})
                if not m:
                    old = core
                yes = k == K and m.bit_count() >= 2
                assert core == (old | {x} if yes else old)
                if rank == 2:
                    events = edge_core(dict.fromkeys(H, 0), 0, k) & base
                    if not m:
                        first = events
                    assert events == (first | extra if yes else first)
    print('One threshold: physical regular blocks in ranks 2, 3, 4 and day-zero events')



def cardinality():
    # Two pairs of rails. A valid mask of size two encodes a row.
    # Enumerate all 16 predicates and expand each minimal true set to
    # a private clique. Other vertices have permanent support, so test
    # raw center degrees and every old face incident to the center.
    cases = 0
    for rank, pred in product((2, 3, 4), range(16)):
        roots = set(range(rank-1))
        keys = [frozenset(roots | {rank+i}) for i in range(4)]
        size = rank+4

        def target(mask):
            if mask.bit_count() < 2:
                return False
            if mask & 3 == 3 or mask & 12 == 12:
                return True
            row = (mask >> 1 & 1) + 2*(mask >> 3 & 1)
            return bool(pred >> row & 1)

        base = set()
        ids = count(rank+4)
        for mask in range(16):
            if not target(mask) or any(target(mask ^ (1 << i)) for i in range(4)
                                       if mask >> i & 1):
                continue
            chosen = set().union(*(keys[i] for i in range(4) if mask >> i & 1))
            chosen.update(next(ids) for _ in range(size-len(chosen)))
            base.update(map(frozenset, combinations(chosen, rank)))
        base.difference_update(keys)
        inventory = list(simplices(base | set(keys)))
        fixed = {e for e in base if 0 in e}
        assert fixed
        labels = defaultdict(set)
        for mask in range(16):
            H = base | {e for i, e in enumerate(keys) if mask >> i & 1}
            result = clique(inventory, H, rank, size)
            assert result == target(mask)
            degree = sum(0 in e for e in H)
            assert degree-len(fixed) == mask.bit_count()
            labels[degree].add(result)
            if pred == 15:
                assert result == (degree >= len(fixed)+2)
            if rank == 2:
                # Orient away from the center. Reverses in the reciprocal
                # version give constant indegree, including absent keys.
                arcs = {tuple(sorted(e)) for e in H}
                assert sum(a == 0 for a, _ in arcs) == degree
                reverse = {tuple(sorted(e, reverse=True)) for e in base | set(keys)}
                assert sum(b == 0 for _, b in reverse) == len(fixed)+4
            cases += 1
        assert all(len(s) == 1 for s in labels.values()) == (pred == 15)
    print('Equal-weight reduction:', cases, 'selector masks across ranks 2, 3, 4')



if __name__ == '__main__':
    saturation()
    cardinality()
    directed()
    simultaneous(3)
    simultaneous(4)
    temporal()
    print('PASS. Local input channels and simultaneous peeling tables.')
