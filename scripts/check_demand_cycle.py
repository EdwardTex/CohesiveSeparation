"""Direct peeling, complete pre-edit spectra, certified peers and path tests."""
from itertools import product

from demand_cycle import Host

models = [('directed', (1, 1)), ('directed', (2, 1)), ('directed', (3, 3)),
          ('signed', (1, 1)), ('signed', (2, 1)), ('signed', (3, 2)),
          ('parts', (1, 1, 1)), ('parts', (1, 2, 1)), ('parts', (2, 3, 2)),
          ('parts', (1, 1, 1, 1)), ('parts', (1, 2, 2, 1))]


def certify(H, enabled, v):
    """Check physical star equality, including orientations, parts and signs."""
    N = H.adj(enabled)
    _, group = H.switch[v]
    x = group[-1]
    assert H.graph(enabled) - H.graph(enabled-{v}) == {H.switch[v][0]}
    for y in group:
        assert N[x] == N[y] and H.part[x] == H.part[y]
        assert not any(y in row for row in N[x])


def profiles():
    cases = 0
    for mode, q in models:
        full = max(q) >= 2 or len(q) >= 4
        for vals in product([False, True], repeat=2):
            logic = [(1, [2]), (1, [0] if vals[0] else []),
                     (2 if full else 1, [1, 3]), (1, [0] if vals[1] else [])]
            H = Host(mode, q, logic, {0})
            N = H.adj(set())
            assert H.peel(N, q) == H.anchor
            for profile in product(range(max(q)+2), repeat=len(q)):
                pred = H.old_bits(N, profile)
                true = H.peel(N, profile)
                assert pred == true, (mode, q, profile, vals, len(pred-true), len(true-pred))
                cases += 1
            certify(H, {0}, 0)
            post = H.peel(H.adj({0}), q)
            expected = all(vals) if full else any(vals)
            assert bool(post-H.anchor) == expected == (H.gates[0] in post)
    return cases


def matrices():
    cases = 0
    for mode, q in models:
        for mask in range(16):
            M = {(i, j) for i, j in product(range(2), repeat=2) if mask >> (2*i+j) & 1}
            # Source, two row switches, two column gates, two column
            # switches, final OR. The return is initially wired.
            logic = [(1, [7]), (1, [0]), (1, [0])]
            logic.extend((1, [1+i for i in range(2) if (i, j) in M]) for j in range(2))
            logic.extend([(1, [3]), (1, [4]), (1, [5, 6])])
            H = Host(mode, q, logic, {1, 2, 5, 6})
            for bits in range(16):
                active = {v for i, v in enumerate([1, 2, 5, 6]) if bits >> i & 1}
                hit = any(1+i in active and 5+j in active for i, j in M)
                core = H.peel(H.adj(active), q)
                assert (core != H.anchor) == hit == (0 in core)
                if active:
                    certify(H, active, max(active))
                cases += 1
    return cases


def observers():
    cases = 0
    for mode, q in models:
        for truth, t in product([False, True], (0, 1, 4)):
            H = Host(mode, q, [(1, [1]), (1, [0] if truth else [])], set())
            group = [H.fresh(0) for _ in range(t+1)]
            if mode == 'parts':
                low = 2
                y = H.fresh(1)
                arms = (2, 3) if H.B == 1 and len(q) >= 4 else (2,)
                for c in arms:
                    z = H.fresh(c)
                    H.join(0, z)
                    H.join(z, y)
                    H.fill([z], {0: 1})
                H.fill([y], {c: 1 for c in arms})
                H.fill(group, {1: 1, low: 1})
            else:
                low = 1
                y = H.fresh(0)
                H.join(0, y, int(mode == 'signed'))
                H.fill([y], {int(mode == 'signed'): 1})
                H.fill(group, {0: 1, low: 1})
            anchor = H.block(low)
            for x in group:
                H.join(y, x)
                edit = H.join(x, anchor, int(mode == 'signed'))
            H.records.remove(edit)
            H.switch[2] = edit, group
            certify(H, {2}, 2)
            old = H.peel(H.adj(set()), q)
            new = H.peel(H.adj({2}), q)
            assert new-old == ({group[-1]} if truth else set())
            assert old <= new
            cases += 1
    return cases



if __name__ == '__main__':
    print('PASS', observers(), 'raw input observers')
    print('PASS', profiles(), 'pre-edit profiles including zero and oversized quotas')
    print('PASS', matrices(), 'two-by-two matrices and switch states')
