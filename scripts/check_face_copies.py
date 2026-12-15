"""Reconstruct replacement sites from p-records and compare independent peelings."""
from collections import Counter
from itertools import count, product

from check_face_branch import peel, subsets
from check_face_shadow import HostFaces, cliques


def layout(e, m):
    anchors = sorted(e)
    return [(anchors[i % len(e)], -i-1) for i in range(m)]


def copy(w, x, j):
    return w-{x} | {j} if x in w else w


def replicate(records, e, m):
    return records | {copy(w, x, j) for x, j in layout(e, m) for w in records}


def compressed(e, family, i, layers):
    # Compute the largest threshold at which each shape survives.
    faces = {w: tuple(subsets(w, i)) for w in family}
    live, out = family, {}
    while live:
        degrees = Counter(x for w in live for x in faces[w])
        support = {x: d if x & e else layers*d for x, d in degrees.items()}
        score = {w: min(support[x] for x in faces[w]) for w in live}
        t = max(min(score.values()), max(out.values(), default=0))
        drop = {w for w in live if score[w] <= t}
        out.update(dict.fromkeys(drop, t))
        live = live-drop
    return out


def check(e, records, m):
    p = len(e)
    original = cliques(records, p, len(set.union(set(), *records)))
    s = max(j for j in original if original[j])
    family = original[s]
    assert all(e <= w for w in family)
    new = replicate(records, e, m)
    before, after = [cliques(r, p, s) for r in (new-{e}, new)]
    assert not after[s+1]
    for j in range(p, s+1):
        assert after[j]-before[j] == {w for w in original[j] if e <= w}
        for w in after[j]-before[j]:
            for x in e:
                assert any(w-{x} < a for a in before[j])
    for i in range(1, s):
        levels, model = [], []
        for on, graph in enumerate((before, after)):
            actual, _ = peel(graph[s], i)
            predicted = compressed(e, family, i, m+on)
            tops = {copy(w, x, j): t for w, t in predicted.items()
                    for x, j in layout(e, m)}
            if on:
                tops.update(predicted)
            assert tops.keys() == graph[s]
            assert all(min(actual[x] for x in subsets(w, i)) == t for w, t in tops.items())
            levels.append(actual)
            model.append(predicted)
        same = all(levels[0].get(x, 0) == t for x, t in levels[1].items() if not e <= x)
        assert same == (model[0] == model[1])
        if m >= len(family):
            assert same


def exhaustive():
    cases = 0
    for p, n, size in [(2, 5, 2), (3, 5, 3)]:
        e = frozenset(range(p))
        pool = range(p, p+n)
        edges = list(subsets(pool, size))
        base = {y for y in subsets(range(p+n), p) if len(y-e) < size}
        for mask in range(1 << len(edges)):
            records = base | {a for i, a in enumerate(edges) if mask >> i & 1}
            family = cliques(records, p, p+n)
            h = len(family[max(j for j in family if family[j])])
            for m in sorted({p, max(p, h)}):
                check(e, records, m)
                cases += 1
    print('PASS.', cases, 'replacement sites from all 2048 links on five exterior points.')


def grid(d):
    e = frozenset((0, 1))
    family = {e | frozenset(2+d*i+x for i, x in enumerate(v))
              for v in product(range(d), repeat=4)}
    return e, family, {x for w in family for x in subsets(w, 2)}


def obstruction():
    e, family, records = grid(2)
    assert len(family) == 16
    x = frozenset((0, 2, 4))
    host = HostFaces(2, 6, count(100))
    host.records.update(records)
    for w in family:
        host.backup(e, w)
    assert [peel(host.layers(off)[6], 3)[0][x] for off in ([e], [])] == [1, 2]
    # At k=16 these 16 witnesses are optimal since E itself needs 16.
    for m in (2, 15):
        check(e, records, m)
        new = replicate(records, e, m)
        for i in range(3, 6):
            before, after = [peel(cliques(r, 2, 6)[6], i)[0] for r in (new-{e}, new)]
            assert all(before.get(z, 0) == t for z, t in after.items() if not e <= z)
    print('PASS. At 16 births, separate backups change (3,6) from 1 to 2. Shared copies freeze ranks 3–5.')
    e, _, records = grid(3)
    y = frozenset((2, 5, 8, 11))
    for m in (2, 3):
        new = replicate(records, e, m)
        assert [peel(cliques(r, 2, 6)[6], 4)[0][y] for r in (new-{e}, new)] == [m, 3]
    print('PASS. Covering both endpoints alone can fail. Three copies suffice on the ternary grid.')


def port():
    # Optimal k=3, p=r=2, s=6. Include a physical wire, floors and fixed units.
    e = frozenset((0, 1))
    t = frozenset((0, 5))
    tops = {e | {2, 3, 4, v} for v in (5, 6, 7)}
    records = {x for w in tops for x in subsets(w, 2)}
    host = HostFaces(2, 6, count(100))
    host.records.update(replicate(records, e, 2))

    def floor(z):
        parts = [[x, next(host.ids)] for x in z]+[[next(host.ids), next(host.ids)]]
        parts += [[next(host.ids)] for _ in range(3)]
        for w in product(*parts):
            host.add(w)

    def unit(z):
        w = host.extend(z)
        for x in subsets(w, 2):
            if x != z:
                host.block(x, 6, 3)

    wire = host.extend(t)
    y = next(x for x in subsets(wire, 2) if not x & t)
    for x in (records | set(subsets(wire, 2)))-{e, y, t}:
        host.block(x, 6, 9)
    floor(t)
    floor(y)
    unit(t)
    for ready in (False, True):
        unit(y)
        pre, post = [host.layers(off)[6] for off in ([e], [])]
        assert post-pre == tops
        for i in range(2, 6):
            before, after = [peel(f, i)[0] for f in (pre, post)]
            changes = {x for x, a in after.items() if not e <= x and a != before.get(x, 0)}
            assert changes == ({t, y} if ready and i == 2 else set())
            if i == 2:
                assert before[t] == before[y] == 2
                assert after[t] == after[y] == 2+ready
    print('PASS. Both wire states with', len(host.records), 'physical edges and three births.')


if __name__ == '__main__':
    obstruction()
    port()
    exhaustive()
