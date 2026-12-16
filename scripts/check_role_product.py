"""Reconstruct physical triangle triples and compare both counting conventions."""
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

from role_product import Rules, Host, Inert


def triangles(records, rules):
    pairs, higher = defaultdict(list), defaultdict(set)
    for a, b, t in records:
        pairs[a, b].append((a, b, t))
        higher[a].add(b)
    assert all(len(v) <= 2 for v in pairs.values())
    for a, b in pairs:
        for c in higher[a] & higher[b]:
            for tri in product(pairs[a, b], pairs[a, c], pairs[b, c]):
                for i, point in enumerate((c, b, a)):
                    x, y, z = tri[i], tri[i-1], tri[i-2]
                    j = rules.r[x[2], y[2], z[2]]
                    if j != -1:
                        yield x, j, point, y, z


def peel(records, rows, quotas, protected, events, tags=None):
    live = records
    while True:
        keys = defaultdict(set)
        for x, j, p, y, z in rows:
            if x in live and y in live and z in live:
                key = tags.get((j, p), p) if tags else p
                keys[x, j].add((y, z) if events and not tags else key)
        nxt = protected | {x for x in live-protected if all(
            len(keys.get((x, j), ())) >= n for j, n in enumerate(quotas))}
        if nxt == live:
            return nxt
        live = nxt


def test(r, matrix, mode='feedback', expand=False, labels=None, role=None):
    h = Host(r, expand, labels, role)
    if mode == 'feedback':
        h.product(matrix)
    else:
        h.unit(matrix, read=mode == 'read')
    fixed = set() if expand else h.permanent
    # In an expanded run independently verify the self-support of all
    # guard records before using them as a fixed subset at every prefix.
    if expand:
        guard = list(triangles(h.permanent, r))
        assert peel(h.permanent, guard, r.need, fixed, False) == h.permanent
        del guard
    rows = [row for row in triangles(h.records, r) if row[0] not in h.permanent]
    tags = {}
    if labels:
        for key, (x, peers) in h.peers.items():
            for z, label in zip((x,)+peers, labels):
                tags[h.role, z] = key, label
    initial = h.records-set(h.edits.values())
    assert {e[:2] for e in initial} == {e[:2] for e in h.records}
    states = {}
    for mask in product((0, 1), repeat=len(h.edits)):
        on = frozenset(s for bit, s in zip(mask, h.edits) if bit)
        present = initial | {h.edits[s] for s in on}
        for name in on:
            if mode != 'feedback':
                continue
            x, peers = h.peers[name]
            assert len(peers) == len(h.tags)-1
            def star(p):
                return {(b if a == p else a, t) for a, b, t in present if p in (a, b)}
            assert all(star(x) == star(y) for y in peers)
        live = peel(present, rows, r.need, h.permanent, False, tags)
        if not labels:
            assert live == peel(present, rows, r.need, h.permanent, True)
        hit = any((0, i) in on and (1, j) in on for i, j in matrix)
        if mode == 'feedback':
            assert (h.probe in live) == hit
        elif mode == 'read':
            for side, j in on:
                if side == 1:
                    assert (h.edits[1, j] in live) == any(
                        (0, i) in on and t == j for i, t in matrix)
        states[on] = hit, live
    count = 0
    for on, (hit, live) in states.items():
        for name in on:
            if mode == 'global' and not name[0] and any(a for a, _ in on):
                continue
            was, old = states[on-{name}]
            if was or mode == 'read':
                continue
            assert bool(live-old-{h.edits[name]}) == hit, (r.r, r.need, on, name)
            count += 1
    return count, len(h.records)


def binary(need, code):
    return Rules(range(2), need, {(a,b,c): code[3*a+b+c]
                 for a,b,c in product(range(2), repeat=3)})


def exhaustive():
    totals = Counter()
    for code in product((-1, 0, 1), repeat=6):
        for need in ((1, 1), (2, 1), (1, 2), (2, 2), (3, 1)):
            r = binary(need, code)
            if not r.u:
                continue
            assert len(r.u) == 2
            if r.h == 1:
                totals[r.unit()[0]] += 1
                for mode in ('global', 'read'):
                    totals['unit edges checked'] += test(r, MATRIX, mode)[0]
            switch = r.switch()
            if r.h == 1:
                assert (not switch) == r.parity()
                totals['parity' if not switch else 'inert' if isinstance(switch[1], Inert)
                       else 'side'] += 1
                if not switch or isinstance(switch[1], Inert):
                    circuits(r)
            if switch:
                totals[need] += 1
                totals['feedback edges checked'] += test(r, {(0, 0)})[0]
            else:
                assert r.h == 1
    return totals


def circuits(r, raw=False):
    for op, l, right in product(('and','or'), (False,True), (False,True)):
        host = Host(r)
        if raw:
            host.raw(op, l, right, 4)
        else:
            host.circuit(op, l, right)
        rows = list(triangles(host.records, r))
        edit = host.edits[0]
        expected = (l and right) if op == 'and' else (l or right)
        for counting in (False, True):
            before = peel(host.records-{edit}, rows, r.need, host.permanent, counting)
            after = peel(host.records, rows, r.need, host.permanent, counting)
            assert host.probe not in before
            assert (host.probe in after) == expected, (r.r, op, l, right)
            if raw or r.switch():
                assert bool(after-before-{edit}) == expected
            if not raw:
                # Non-guard live records before opening are exactly the
                # productive switches and their alternatives.
                switch_pair = edit[:2]
                x, peers = host.peers[0]
                center = next(u for u in switch_pair if u != x)
                opened = {(min(center,v), max(center,v)) for v in (x,)+peers}
                if r.switch() and isinstance(r.switch()[1], Inert):
                    assert before == host.permanent
                else:
                    assert before == host.permanent | {e for e in host.records-{edit}
                        if e[:2] in opened and e[2] in r.u}


def check_parity():
    r = binary((1, 1), (0, 1, 0, 1, 0, 1))
    for op, l, right in product(('and','or'), (False,True), (False,True)):
        h = Host(r)
        h.circuit(op, l, right, raw_parity=True)
        rows = list(triangles(h.records, r))
        edit = h.edits[0]
        expected = (l and right) if op == 'and' else (l or right)
        pre = peel(h.records-{edit}, rows, r.need, h.permanent, False)
        post = peel(h.records, rows, r.need, h.permanent, False)
        assert bool(post-pre-{edit}) != expected
    count = 0
    pairs = list(combinations(range(4), 2))
    for codes in product(range(4), repeat=6):
        records = {(a, b, i) for (a,b), m in zip(pairs, codes) for i in range(2) if m & (1<<i)}
        pre = peel(records, list(triangles(records, r)), r.need, set(), False)
        for (a,b), m in zip(pairs,codes):
            if m not in (1,2):
                continue
            edit = a,b,2-m
            ts = list(triangles(records|{edit}, r))
            touched = {x for x, _, _, y, z in ts if edit in (x,y,z)}
            raw = {j for x, j, _, _, _ in ts if x == edit}
            post = peel(records|{edit}, ts, r.need, set(), False)
            local = len(raw)==2 and bool((touched|{(a,b,m-1)})-pre-{edit})
            assert local == bool(post-pre-{edit})
            count += 1
    return count


def random_cases():
    rng = Random(4727)
    count = 0
    for n, need in [(3, (1, 1)), (3, (2, 1)), (3, (1, 2, 1)), (4, (1, 1, 1))]:
        for _ in range(128):
            t = {}
            for a,b,c in product(range(n), repeat=3):
                if b <= c:
                    t[a,b,c] = t[a,c,b] = rng.randrange(-1, len(need))
            r = Rules(range(n), need, t)
            if not r.u:
                continue
            if r.h == 1:
                test(r, MATRIX, 'global')
                test(r, MATRIX, 'read')
            if r.switch():
                test(r, {(0, 0)})
            count += 1
    return count


def check_rank(p, modulus):
    """Lift two triangles sharing a base. The two tips are post-edit peers."""
    anchors = tuple(range(4, p+2))
    h = 2
    cases = (0, 1)
    count = 0
    for extra in cases:
        records = {(0, 2, 0), (1, 2, 0), (0, 3, 1), (1, 3, 1),
                   (2, 3, 0), (2, 3, 1), (1, 2, 1)}
        if extra:
            records.add((0, 2, 1))
        primary = defaultdict(list)
        for u, v, a in records:
            primary[frozenset((u, v, *anchors))].append(a)
        aux, support = {}, defaultdict(set)
        ids = iter(range(p+2, 10**6))
        for omit in anchors:
            groups = [(0, 1), (2,), (3,)] + [(a,) for a in anchors if a != omit] + [()]
            code = dict.fromkeys(range(p+2), 0)
            parts = []
            for group in groups:
                private = {next(ids): i for i in range(modulus) for _ in range(h)}
                code.update(private)
                parts.append((*group, *private))
            for simplex in product(*parts):
                faces = [frozenset(simplex)-{x} for x in simplex]
                values = [sum(code[y] for y in face) % modulus for face in faces]
                role = sum(values) % modulus % 2
                for x, face, value in zip(simplex, faces, values):
                    assert aux.setdefault(face, value) == value
                    support[face, role].add(x)
        assert all(len(support[f, j]) >= h for f in aux for j in cases)
        assert not primary.keys() & aux.keys()
        if extra:
            for table in (primary, aux):
                assert {f-{0}: table[f] for f in table if 0 in f} == {
                    f-{1}: table[f] for f in table if 1 in f}
        # A paid simplex must contain the anchors and three primary faces.
        # Reconstruct candidates independently by joining pairs of faces.
        found = set()
        for f, g in combinations(primary, 2):
            s = f | g
            faces = [s-{x} for x in s]
            if len(s) != p+1 or not all(e in primary or e in aux for e in faces):
                continue
            edges = sorted((tuple(sorted(e-set(anchors))), primary[e])
                           for e in faces if e in primary)
            assert len(edges) == 3
            for triple in product(*[[(u, v, a) for a in values] for (u, v), values in edges]):
                found.add(triple)
        expected = {tuple(sorted(tri)) for tri in combinations(records, 3)
                    if len({e[:2] for e in tri}) == 3 and len({x for u,v,_ in tri for x in (u,v)}) == 3}
        assert found == expected
        count += len(aux)
    return count



MATRIX = {(0, 0), (0, 1), (1, 1)}
if __name__ == '__main__':
    print('PASS. Auxiliary face counts for ranks 3 and 4', check_rank(3, 2), check_rank(4, 3))
    print('PASS. Parity, eight raw circuits and edit count', check_parity())
    print('PASS. Binary table census', dict(exhaustive()))
    print('PASS. Productive samples among 512 larger rules', random_cases())
    parity = (0, 1, 0, 1, 0, 1)
    for need in ((2, 1), (3, 2)):
        print('PASS. Signed parity, three cells', need, test(binary(need, parity), MATRIX))
    for need in ((1, 1), (2, 1), (2, 3)):
        rule = binary(need, parity)
        circuits(rule)
        if max(need) > 1:
            circuits(rule, raw=True)
    circuits(binary((1, 1), (0, 0, 1, 0, 1, -1)))
    print('PASS. Strict, unit and many-peer circuits')
    for labels, role in [((2, 0, 0, 0), 0), ((1, 2, 0, 0, 0), 1), ((0,), 1)]:
        test(binary((2, 3), parity), MATRIX, labels=labels, role=role)
    print('PASS. Repeated labels and a failing smaller quota')
    print('PASS. Expanded guard blocks', test(binary((2, 1), parity), {(0, 0)}, expand=True))
