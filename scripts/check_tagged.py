"""Independent row peeling, physical edits and the old-table index."""
from collections import Counter, defaultdict, deque
from itertools import combinations, product
from random import Random

from bipartite_gates import incidence
from check_bipartite import core
from check_face_anchor import maximal
from check_face_branch import subsets
from check_face_shadow import cliques
from tag_index import TagIndex


def peel(rows, key, ranks):
    """One test per rank. For each demand, count distinct keys from scratch."""
    while rows:
        bad = set()
        for rank, need in ranks:
            incident = defaultdict(set)
            for w in rows:
                for x in subsets(w, rank):
                    incident[x].add(w)
            for extension in incident.values():
                if any(len({key[w][i] for w in extension}) < k for i, k in enumerate(need)):
                    bad.update(extension)
        if not bad:
            break
        rows -= bad
    return rows


def table(rows, key, r, need):
    incident = defaultdict(set)
    demand = {}
    for w in rows:
        for x in subsets(w, r):
            incident[x].add(w)
            if x not in demand:
                demand[x] = [Counter() for _ in need]
            for c, z in zip(demand[x], key[w]):
                c[z] += 1
    bad = deque(x for x, cs in demand.items() if any(len(c) < k for c, k in zip(cs, need)))
    while bad:
        x = bad.popleft()
        for w in list(incident[x]):
            for y in subsets(w, r):
                incident[y].remove(w)
                for c, z, k in zip(demand[y], key[w], need):
                    c[z] -= 1
                    if not c[z]:
                        del c[z]
                        if len(c) == k - 1:
                            bad.append(y)
    return {x for x, ext in incident.items() if ext}


def quotient():
    rng = Random(60087)
    tests = alias = strict = 0
    for m in (1, 2, 3):
        for d in range(m):
            for _ in range(200):
                rows = {w for w in subsets(range(6), m) if rng.randrange(4)}
                key = {w: (rng.randrange(4), rng.randrange(3)) for w in rows}
                need = (rng.randint(1, 4), rng.randint(1, 3))
                tags = {v: (rng.randrange(3), rng.randrange(2)) for v in range(6, 11)}
                for size in (3, 4, 5):
                    choices = range(6, 6+size)
                    t = [len({tags[v][i] for v in choices}) for i in range(2)]
                    floor = tuple((k+n-1)//n for k, n in zip(need, t))
                    ext = {w | {v}: tuple(zip(key[w], tags[v])) for w in rows for v in choices}
                    kept = peel(set(ext), ext, [(d+1, need)])
                    reduced = peel(set(rows), key, [(d, need), (d+1, floor)])
                    assert kept == {w | {v} for w in reduced for v in choices}
                    alias += t != [size, size]
                    naive = tuple((k+size-1)//size for k in need)
                    strict += reduced != peel(set(rows), key, [(d, need), (d+1, naive)])
                    tests += 1
    assert strict > 0
    print("PASS. Product projections", tests, "with collisions", alias, "wrong using point count", strict)


def stars():
    # The same two keys may collide on one demand and separate on the other.
    rng = Random(7201)
    passed = pinned = shared = 0
    for m in (1, 2, 3):
        for d in range(m):
            for _ in range(60):
                rows = {w for w in subsets(range(6), m) if rng.randrange(5)}
                key = {w: (rng.randrange(4), rng.randrange(3)) for w in rows}
                need = (rng.randrange(2, 5), 2)
                cuts = []
                for size in range(m):
                    for a in subsets(range(6), size):
                        cut = {w for w in rows if a <= w}
                        stable = peel(set(cut), key, [(d, need)])
                        if stable:
                            cuts.append((cut, stable))
                if not cuts:
                    continue
                cut, stable = min(cuts, key=lambda t: len(t[0]))
                degrees = defaultdict(set)
                for w in stable:
                    for x in subsets(w, d+1):
                        for i in range(2):
                            degrees[x, i].add(key[w][i])
                b = max((need[i]-1)//len(v)+1 for (_, i), v in degrees.items())
                assert 2 <= b <= max(need)
                a = range(6, 6+b)
                c = range(a.stop, a.stop+max(need)+1)
                edit = frozenset((a.start, c.start))
                # Full rows define a hereditary family encoded with p=2 only
                # when the cut is flag. This part tests the abstract construction.
                ext = {w | {u, v}: tuple((z, u, max(c.start+1, v)) for z in key[w])
                       for w in cut for u in a for v in c}
                old = {w for w in ext if not edit <= w}
                high = table(ext, ext, d+2, need)
                low = table(old, ext, d+2, need)
                gains = {x for x in high-low if not edit <= x}
                assert high == {x for w in peel(set(ext), ext, [(d+2, need)]) for x in subsets(w, d+2)}
                assert gains and all(c.start in x and a.start not in x for x in gains)
                assert len(ext) - len(old) == len(cut)
                shared += any(len({key[w][i] for w in cut}) < len(cut) for i in range(2))
                pinned += len(cut) < len(rows)
                passed += 1
    print("PASS. Multi-demand lifts", passed, "proper cuts", pinned, "shared keys on retained rows", shared)


def replay(n, p, r, s, records, edits, key, need, check_frozen=False):
    def solve():
        levels = cliques(records, p, s)
        assert not levels[s+1]
        faces = set().union(*levels.values())
        return maximal(faces), table(levels[s], key, r, need), levels[s]
    old, low, _ = solve()
    index = TagIndex(n, p, r, low)
    scan = TagIndex(n, p, r, low, counters_only=True) if p == r else None
    total = fresh = 0
    for e, pairs in edits:
        x, y = pairs[0]
        assert e not in records
        records.add(e)
        new, high, rows = solve()
        assert old <= new and new-old == {w for w in new if e <= w}
        assert low <= high
        # Validate the supplied swap directly on the physical full rows.
        for u, v in pairs:
            assert u in e and v not in e
            for w in rows:
                if u in w or v in w:
                    assert not {u, v} <= w
                    mate = w ^ {u, v}
                    assert mate in rows and key[w] == key[mate]
        assert high == low | {(w - {y}) | {x} for w in low if y in w}
        grown, born = index.insert(e, x, y)
        if scan is not None:
            assert scan.insert(e, x, y) == (grown, born) and scan.live == high
        assert index.live == high and grown == {w for w in high-low if not e <= w}
        assert born == {w for w in high if e <= w}
        if check_frozen:
            assert not grown
        total += len(grown)
        fresh += len(born)
        old, low = new, high
    return total, fresh


def histories():
    results = []
    for p, r, s in [(2, 2, 3), (2, 3, 4), (3, 3, 4), (3, 4, 5)]:
        for shield in (False, True):
            parts = []
            covered = p if shield else p-1
            n = 0
            color = {}
            for j in range(s):
                width = 7 if j < covered else 3
                parts.append(list(range(n, n+width)))
                for v in parts[-1]:
                    color[v] = n if j < covered and v < n+5 else v
                n += width
            full = {frozenset(w) for w in product(*parts)}
            # Channel two merges the last two points of the unedited last part.
            key = {w: (frozenset(color[v] for v in w),
                       frozenset(min(color[v], n-2) for v in w)) for w in full}
            records = {t for w in full for t in subsets(w, p)}
            edits = []
            for j in range(1, 5):
                pairs = [(t[j], t[0]) for t in parts[:covered]]
                e = frozenset([x for x, _ in pairs]+[t[0] for t in parts[covered:p]])
                edits.append((e, pairs))
            records -= {e for e, _ in edits}
            out = replay(n, p, r, s, records, edits, key, (3, 2), shield)
            assert bool(out[0]) != shield and out[1] > 0
            results.append((p, r, shield, *out))
    print("PASS. Certified histories (p,r,all covered,old promotions,new live)", results)


def different_partners():
    # Four points carry 00,01,10,11. Preserving one bit flips the other
    # uniformly, so no common partner preserves both keys.
    for r in (1, 2, 3):
        parts = [range(4)] + [range(4+2*j, 6+2*j) for j in range(r)]
        full = {frozenset(w) for w in product(*parts)}
        key = {w: ((min(w)//2, w - {min(w)}), (min(w)%2, w - {min(w)})) for w in full}
        edit = frozenset([0, 4])
        records = {t for w in full for t in subsets(w, 2)}
        post = cliques(records, 2, r+1)[r+1]
        pre = cliques(records-{edit}, 2, r+1)[r+1]
        assert post == full and not any(w for w in pre if edit <= w)
        low, high = [table(rows, key, r, (2, 2)) for rows in (pre, post)]
        assert high - low
        assert all(not any(0 in w and z in w for w in full) for z in [1, 2, 3])
        for i, y in enumerate((1, 2)):
            image = {w: frozenset(v ^ y if v < 4 else v for v in w) for w in full}
            assert set(image.values()) == full
            for w, u in image.items():
                assert key[w][i] == key[u][i] and key[w][1-i] != key[u][1-i]
                assert (w - {0}) <= u if 0 in w else True
                assert key[w][1-i][0] == 1-key[u][1-i][0]
            index = TagIndex(4+2*r, 2, r, low)
            promoted, added = index.insert(edit, 0, y)
            assert promoted == {w for w in high-low if not edit <= w}
            assert index.live == high and added == {w for w in high if edit <= w}
    print("PASS. Separate partners in two demands, including vertex and edge objects.")


def circuit(bits, k):
    # Use the repo's (k,k)-core circuit. Remove the switch column y in
    # the base. This has the same effect on the other vertices as removing
    # its last edge, since the incomplete column cannot be live.
    asks = [[[4]] if v else [[]] for v in bits] + [[[0, 1]], [[2], [3], [5]], [[4]]]
    cells, [(x, y)], marks, _ = incidence(asks, [5], k, k)
    yes = (bits[0] or bits[1]) and bits[2]
    left, right = core(cells, k, k)
    before = {e for e in cells if e[1] != y}
    old_left, old_right = core(before, k, k)
    assert (old_left, old_right) == core(cells - {(x, y)}, k, k)
    assert (marks[4] in left) == yes and marks[4] not in old_left
    assert (y in right) == yes
    vertices = set().union(*cells)
    assert {x for x, _ in cells}.isdisjoint({y for _, y in cells})
    start = max(vertices)+1
    choices = range(start, start+k+1)
    edit = frozenset([start, y])
    records = {frozenset(e) for e in cells} | {frozenset((v, u)) for v in vertices for u in choices}
    labels = {frozenset((a, b, u)): ((a, b, max(start+1, u)),)
              for a, b in cells for u in choices}
    post = cliques(records, 2, 3)
    pre = cliques(records-{edit}, 2, 3)
    assert not post[4] and post[3] == labels.keys()
    assert len(post[3]-pre[3]) == k
    assert maximal(pre[2] | pre[3]) <= maximal(post[2] | post[3])
    low, high = [table(levels[3], labels, 2, (k,)) for levels in (pre, post)]
    assert {v for v in vertices if {v, start} in high} == left | right
    assert {v for v in vertices if {v, start} in low} == old_left | old_right
    index = TagIndex(start+k+1, 2, 2, low)
    promoted, born = index.insert(edit, start, start+1)
    assert index.live == high and bool(promoted) == bool(born) == yes
    assert ({marks[4], start} in promoted) == yes


if __name__ == "__main__":
    quotient()
    stars()
    histories()
    different_partners()
    for k in (3, 4):
        for bits in product((False, True), repeat=3):
            circuit(bits, k)
    print("PASS. 16 bipartite Core to keyed Truss circuits at the first birth budget.")
