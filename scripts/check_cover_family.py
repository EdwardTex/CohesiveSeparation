"""Enumerate small rules and reconstruct simultaneous receipts on actual hosts."""
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

from role_product import Inert
from cover_family import Cover, CoverHost
from check_role_product import MATRIX


def triangles(records):
    at, above = defaultdict(list), defaultdict(set)
    for x, y, a in records:
        assert x < y
        at[x, y].append((x, y, a))
        above[x].add(y)
    assert all(len(v) <= 2 for v in at.values())
    for x, y in at:
        for z in above[x] & above[y]:
            yield from product(at[x, y], at[y, z], at[x, z])


def peel(r, present, guards, events=False):
    rows = []
    for tri in triangles(present):
        for i, x in enumerate(tri):
            if x in guards:
                continue
            y, z = tri[i-1], tri[i-2]
            vertex, = set(y[:2]) & set(z[:2])
            for j in r.r[x[2], y[2], z[2]]:
                key = (y, z) if events is True or events == 'mixed' and j % 2 else vertex
                rows.append((x, j, y, z, key))
    live = present
    while True:
        count = defaultdict(set)
        for x, j, y, z, key in rows:
            if x in live and y in live and z in live:
                count[x, j].add(key)
        nxt = guards | {x for x in live-guards if all(
            len(count[x, j]) >= k for j, k in enumerate(r.need))}
        if nxt == live:
            return live
        live = nxt


def check_host(h):
    if h.expand:
        assert peel(h.rules, h.permanent, set()) == h.permanent
    old = h.records-set(h.edits.values())
    assert {e[:2] for e in old} == {e[:2] for e in h.records}
    assert all(sum(e[:2] == f[:2] for f in old) == 1 for e in h.edits.values())
    for x, peers in h.peers.values():
        def star(v):
            return {(a if b == v else b, t) for a,b,t in h.records if v in (a,b)}
        assert all(star(x) == star(y) and (x, y) not in {(a,b) for a,b,_ in h.records}
                   for y in peers)
    return old


def evaluate(dag):
    bits = []
    for gate in dag:
        if isinstance(gate, bool):
            bits.append(gate)
        else:
            op, l, r = gate
            bits.append(bits[l] and bits[r] if op == 'and' else bits[l] or bits[r])
    return bits[-1]


def circuits(rule, mode, full=False, expand=False):
    tests = [(False, True, ('and', 0, 1)), (True, True, ('or', 0, 1))]
    if full:
        tests = [(l, r, (op, 0, 1)) for l,r,op in product((False, True), (False, True), ('or', 'and'))]
        tests += [(l,r,('or',0,1),('and',2,1),('and',2,2),('or',3,4))
                  for l,r in product((False, True), repeat=2)]
    count = 0
    for dag in tests:
        h = CoverHost(rule, expand)
        h.circuit(dag, mode, 3 if mode == 'raw' else 0)
        old = check_host(h)
        for event in (False, True, 'mixed') if full else (False,):
            pre = peel(rule, old, h.permanent, event)
            post = peel(rule, h.records, h.permanent, event)
            changes = (post & old)-pre
            out = evaluate(dag)
            assert pre <= post
            if mode == 'raw':
                assert changes == (set() if out else {h.probe})
                assert h.probe in post and h.edits[0] in post
            else:
                assert h.probe not in pre and (h.probe in changes) == out
                if mode == 'feedback':
                    assert bool(changes) == out
            count += 1
    return count, len(h.records)


def matrix(r, full=False):
    h = CoverHost(r)
    m = MATRIX if full else {(0, 0)}
    common = r.star_rule()
    if common:
        h.common_product(m)
    else:
        h.product(m)
    old = check_host(h)
    snapshots = {}
    for mask in product((False, True), repeat=len(h.edits)):
        on = frozenset(k for k, b in zip(h.edits, mask) if b)
        records = old | {h.edits[k] for k in on}
        live = peel(r, records, h.permanent)
        if full:
            assert live == peel(r, records, h.permanent, True)
            assert live == peel(r, records, h.permanent, 'mixed')
        hit = any((0,i) in on and (1,j) in on for i,j in m)
        if not common:
            assert (h.probe in live) == hit
        snapshots[on] = live, hit
    count = 0
    for on, (live, hit) in snapshots.items():
        for k in on:
            before, was = snapshots[on-{k}]
            if not was:
                assert bool(live-before-{h.edits[k]}) == hit
                count += 1
    return count


def binary(code, quotas):
    return Cover(range(2), quotas,
                 {(a,b,c): {i for i in range(len(quotas)) if code[3*a+b+c] >> i & 1}
                  for a,b,c in product(range(2), repeat=3)})


def matching_from_truth_table(r):
    """Only read the original masks. Enumerate all available sets of recipes."""
    assert r.h == 1
    edges = [(x,y) for x in r.letters for y in r.letters if x <= y]
    full = set(r.roles)
    common = None
    for a in r.letters:
        failures = set()
        for mask in range(1 << len(edges)):
            w = frozenset(e for i,e in enumerate(edges) if mask & (1 << i))
            received = set().union(*(r.r[a,b,c] for b,c in w))
            if received == full:
                continue
            if all(received | r.r[a,b,c] == full for b,c in set(edges)-w):
                failures.add(w)
        if common is None:
            common = failures
        if common != failures:
            return False
    row = {b: tuple(tuple(sorted((b,c))) in w for c in r.letters for w in common)
           for b in r.letters}
    for w in common:
        neighbours = defaultdict(set)
        for a,b in w:
            neighbours[row[a]].add(row[b])
            neighbours[row[b]].add(row[a])
        if any(len(values) > 1 for values in neighbours.values()):
            return False
    return True


def compare_colors():
    all_three = Cover(range(3), (1,)*3,
                      {(a,b,c): {(b+c)%3} for a,b,c in product(range(3), repeat=3)})
    # Two distinct names can have identical rows after taking the quotient.
    repeated = Cover(range(4), (1,)*3,
                     {(a,b,c): set(range(3))-{(b+c)%3} for a,b,c in product(range(4), repeat=3)})
    for r, expected in [(all_three, False), (ternary(), True), (repeated, True)]:
        assert matching_from_truth_table(r) == r.star_rule() == (r.select() is None) == expected
    return circuits(all_three, 'feedback'), circuits(repeated, 'raw')



def check_binary():
    counts = Counter()
    # All non-full receipt masks in three roles.
    for code in product(range(7), repeat=6):
        r = binary(code, (1,1,1))
        if not r.u:
            continue
        walk = r.select()
        assert (walk is None) == r.star_rule() == matching_from_truth_table(r)
        mode = 'star' if not walk else 'middle' if isinstance(walk[1], Inert) else 'side'
        counts[mode] += 1
        if walk and walk[2]:
            counts['padded'] += 1
        if counts[mode] <= 5 or walk and walk[2] and counts['padded'] <= 5:
            circuits(r, 'raw')
            circuits(r, 'designated' if not walk else 'feedback')
            matrix(r, True)
    return counts


def ternary(k=1):
    return Cover(range(3), (k,)*3,
                 {(a,b,c): set(range(3))-{(b+c) % 3} for a,b,c in product(range(3), repeat=3)})


def check_star():
    r = ternary()
    assert r.star_rule()
    # All subsets of at most two labels for the three pairs of a triangle.
    sizes = [s for n in range(3) for s in combinations(range(3), n)]
    count = 0
    for assignments in product(sizes, repeat=3):
        records = {(a,b,t) for (a,b), types in zip(combinations(range(3),2), assignments) for t in types}
        pre = peel(r, records, set())
        for a,b,z in records:
            if sum(e[:2] == (a,b) for e in records) != 1:
                continue
            for j in set(range(3))-{z}:
                new = (a,b,j)
                post = peel(r, records | {new}, set())
                colors = {(u[2]+v[2])%3 for u,v in combinations(records,2)
                          if u[:2] != v[:2] and (a,b) not in (u[:2], v[:2])}
                assert bool((post & records)-pre) == (len(colors)>1 and pre != records)
                count += 1
    return count


def more():
    rng = Random(312728)
    counts = Counter()
    for _ in range(400):
        n = rng.choice((3, 4))
        need = rng.choice(((1,1,1),(2,2,2),(1,2,3),(3,1,1)))
        table = {}
        for a,b,c in product(range(n), repeat=3):
            if b <= c:
                mask = rng.randrange(7)
                table[a,b,c] = table[a,c,b] = {i for i in range(3) if mask >> i & 1}
        r = Cover(range(n), need, table)
        if not r.u:
            continue
        counts['raw'] += circuits(r, 'raw')[0]
        if len(set(need)) == 1:
            assert (r.select() is None) == r.star_rule()
            counts['edges'] += matrix(r)
            counts['feedback'] += circuits(r, 'designated' if r.star_rule() else 'feedback')[0]
    return counts


def triple():
    # At receiver 0, every pair of diagonal recipes still fails.
    # At receivers 1 and 2, even all three diagonals fail.
    diag = {(u,u) for u in range(3)}
    singles = [{e} for e in combinations(range(3), 2)]
    masks = {}
    for a in range(3):
        forbidden = singles + ([diag]*3 if a else [diag-{x} for x in sorted(diag)])
        for b,c in product(range(3), repeat=2):
            masks[a,b,c] = {j for j, f in enumerate(forbidden) if tuple(sorted((b,c))) not in f}
    r = Cover(range(3), (1,)*6, masks)
    walk, z, pads = r.select()
    assert isinstance(z, Inert) and walk[0].dst[0] == 0
    assert {(walk[0].src[0], walk[0].side), (walk[1].side, walk[1].dst[0]), *pads} == diag
    for x,y in combinations(sorted(diag), 2):
        assert len(r.r[(0,)+x] | r.r[(0,)+y]) < 6
    return circuits(r, 'raw', True), circuits(r, 'feedback', True), matrix(r, True)


def exclusive():
    # This includes all productive exclusive two-letter tables, with
    # simultaneous key conventions and three extra copies of the marked star.
    total = 0
    for code in product((0,1,2), repeat=6):
        r = binary(code, (1,1))
        if r.u:
            total += circuits(r, 'raw')[0]
    assert total == 288
    return total


def physical():
    r = binary((1,2,1,2,1,2), (1,1))
    h = CoverHost(r, expand=True)
    h.circuit((True, False, ('and',0,1)), 'raw', 2)
    old = check_host(h)
    # Repeel all edges, including guards, without a permanent-record oracle.
    for events in (True, False):
        pre = peel(r, old, set(), events)
        post = peel(r, h.records, set(), events)
        assert (post & old) - pre == {h.probe}
    return len(h.records)



def pruning_and_duplicates():
    for k in (1, 2):
        r = Cover(range(3), (k,k), {(a,b,c): {(b+c)%2}
                                   for a,b,c in product(range(2), repeat=3)})
        assert r.u == [0,1] and not r.star_rule()
        if k == 1:
            assert r.select()[1] == 2
        circuits(r, 'raw')
        circuits(r, 'feedback')
        matrix(r)
    r = Cover(range(3), (1,4,2,3), {(a,b,c): ({0,1,2} if (b+c)%2 == 0 else {2,3})
                                    for a,b,c in product(range(3), repeat=3)})
    assert not r.complete and len(r.local[0]) == 2
    return circuits(r, 'raw')


if __name__ == '__main__':
    print('Pruning, identical and redundant clauses', pruning_and_duplicates())
    print('Color comparison', compare_colors())
    print('Three necessary diagonal recipes', triple())
    print('Expanded records', physical())
    print('Exclusive raw circuits', exclusive())
    print('Ternary star edits', check_star())
    for k in (1,2,3):
        r = ternary(k)
        print('Three-color Latin square', k, circuits(r, 'raw', True),
              circuits(r, 'designated' if k == 1 else 'feedback', True), matrix(r, True))
    print('Random', more())
    print('Census', check_binary())
