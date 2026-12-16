"""Regenerate the certificates and compare physical and logical joint peeling."""
from itertools import product
from pathlib import Path

from blend import logical, peel, relations, subsets, subdivisions
from check_rank_switch import profiles, changed_pairs
from quiet import QuietHost, terminal


def sample(p):
    ids = iter(range(1000))
    return terminal(p, next(ids), next(ids), lambda n: [next(ids) for _ in range(n)])


def face_check(p, r, site, old):
    E, B, F, G, backups, pts = site
    pre = [old, {F, G, *backups}]
    post = [old | {E}, pre[1] | {B}]
    domain = set(profiles(old, r))
    lower = (p+1-r, 1)
    excluded = set()
    if r == 2 and p == 7:
        lower = (11, 2)
    if r == 2 and p == 8:
        lower = (8, 1)
        tag, = backups[-1]-B
        excluded = {frozenset([tag, x]) for x in pts[6:8]}
    safe = domain-excluded
    assert set(subsets(B, r)) <= safe
    for g, limit in zip(pre, lower):
        c = profiles(g, r, excluded)
        assert all(c[x] >= limit for x in safe)
    dead, rounds = set(), []
    while True:
        upper = [profiles(g, r, dead) for g in post]
        drop = {x for x in domain-dead if all(c[x] <= lim for c, lim in zip(upper, lower))}
        assert drop
        rounds.append(len(drop))
        if any(x <= E for x in drop):
            return len(domain), lower, rounds
        dead |= drop


def barriers(p, site):
    E, B, F, G, copies, pts = site
    a, c = pts[:2]
    assert B & F & G == {a, c, pts[-1]}

    def wall(e, pool, paid):
        assert not (paid and {a, c} <= e)
        assert all(len(e & f & g) >= 3 for f, g in product(pool, repeat=2))

    pool = [*copies, F, G, B]
    for A in copies[:2]:
        wall(A-{pts[2 if p == 6 else 6]}, pool, True)
    pool = [*copies[2:], F, G, B]
    for A in copies[2:]:
        wall(A-{a}, pool, True)
    for C in [F, G]:
        wall(C-{a}, [F, G], True)
    for C in [F, G, B]:
        wall(C-{next(iter(C-{a, c, pts[-1]}))}, [F, G, B], False)


def local(p, certificate):
    site = sample(p)
    E, B, F, G, copies, pts = site
    barriers(p, site)
    old = set().union(*(set(subsets(s, p)) for s in [F, G, *copies]))
    # A wire used by a reader provides the pair at threshold one.
    fixed = {frozenset([i, -1]): 1 for i in pts[:2]}
    faces, groups, pairs = relations(old | {E}, p, fixed)
    assert set(faces) == {B, F, G, *copies}
    assert all(any(len(groups[e]) == 1 for e in g) for g in faces.values())
    assert E not in old and groups[E] == [faces[B]]
    assert all(any(s <= t for t in copies) for s in subsets(E, p-1))
    for edit, pay in product([False, True], repeat=2):
        live = peel(old | ({E} if edit else set()), groups, pairs, 1, fixed if pay else {})
        expected = faces[B] | faces[F] | faces[G] if edit and pay else set()
        assert live == expected
    if p == 6:
        assert changed_pairs(faces, B) == {(2, 3)}
        return 0
    for r in range(2, p):
        size, cut, rounds = face_check(p, r, site, old)
        if p <= 9:
            assert rounds == certificate[p, r]
            print(p, r, size, cut, rounds)
    return p-2


def feedback(p):
    # Root = master AND q. q = x AND y. Each reader also requests root.
    free = [set() for _ in range(4)]
    gates, lines, _ = subdivisions(free, [(0, 1, 1), (1, 0, 2), (1, 1, 3),
                                          (2, 1, 0), (3, 1, 0)])
    readers = [0, 2, 3]
    host = QuietHost(p, gates, lines, readers)
    fixed = host.weights()
    faces, groups, pairs = relations(host.records(readers), p, fixed)
    for E, B, *_ in host.sites.values():
        assert groups[E] == [faces[B]]
    states = {}
    for bits in product([False, True], repeat=3):
        on = frozenset(x for b, x in zip(bits, readers) if b)
        enabled = [f | {0} if x in on else f for x, f in enumerate(gates)]
        alive = logical(enabled, lines, range(len(lines)))
        states[on] = peel(host.records(on), groups, pairs, 1, fixed)
        assert states[on] == host.expected_records(alive, on)
        assert bool(states[on]) == all(bits)
    for on, after in states.items():
        for x in on:
            old = host.records(on-{x})
            before = states[on-{x}]
            assert not before
            assert bool((after-before) & old) == (host.sites[x][0] in after) == (len(on) == 3)


def keyed(p=7, *, compiler=None):
    from check_keyed import greatest
    from quiet import compile_keyed

    # Two rules for the first key, feedback through object 1, and a second demand.
    system = [
        [(2, [[({0}, set()), ({1}, set())], [(set(), {1})]]),
         (1, [[({2}, {2})]])],
        [(1, [[(set(), {0})]])],
        [],
    ]
    host, objects, echoes = (compiler or compile_keyed)(p, system, 0, 3, copies=8)
    fixed = host.weights()
    faces, groups, pairs = relations(host.records(host.readers), p, fixed)
    for E, B, *_ in host.sites.values():
        if p == 5:
            assert len(groups[E]) == 2 and faces[B] in groups[E]
        else:
            assert groups[E] == [faces[B]]
    states = {}
    for bits in product([False, True], repeat=4):
        on = frozenset(i for i, b in enumerate(bits) if b)
        truth = greatest(system, {i-1 for i in on if i})
        yes = bits[0] and 0 in truth
        live = peel(host.records(on), groups, pairs, 1, fixed)
        states[on] = live
        assert bool(live) == yes
        assert (host.main[0] <= live) == yes
        if p == 5:
            for x, (_, _, _, _, data, awake) in host.sites.items():
                assert live & data == (awake if yes and x in on else set())
        assert {i for i, x in enumerate(objects) if host.main[x] <= live} == (
            truth if yes else set())
        assert all((host.main[x] <= live) == yes for x in echoes)
    count = 0
    for on, after in states.items():
        for bit in on:
            if not states[on-{bit}]:
                count += 1
                assert (host.sites[bit][0] in after) == bool(after)
                if after:
                    assert len(after & host.records(on-{bit})) >= (p+1)*len(echoes)
    print(f"PASS. 16 keyed states, {count} steps from a false state, {len(echoes)} output copies.")



def main():
    keyed()
    doc = (Path(__file__).resolve().parents[1]/"docs/QUIET.md").read_text()
    table = doc.split("| $r$ | 7 | 8 | 9 |")[1].split("\n\n")[0]
    certificate = {}
    for row in table.strip().splitlines()[1:]:
        rank, *cells = row.strip("|").split("|")
        for p, cell in enumerate(cells, 7):
            if cell.strip() != "—":
                certificate[p, int(rank)] = list(map(int, cell.split(",")))
    assert len(certificate) == 18
    assert sum(local(p, certificate) for p in range(6, 11)) == 26
    for p in [6, 7, 8]:
        feedback(p)
    print("PASS. 20 local states, 26 face cuts, 24 physical network states, 36 insertions.")


if __name__ == '__main__':
    main()
