"""Every negative prefix of the support-one reduction has zero old bit flips."""
from itertools import product
from bipartite_gates import Board
from check_caps import butterflies


def active(cells):
    return set().union(*butterflies(cells))


def test(n):
    tests = 0
    for bits in product([0, 1], repeat=n*n):
        M = {(i, j) for i, j in product(range(n), repeat=2) if bits[i*n+j]}
        host = Board()
        x, z = host.fresh(2)
        A, T, Y = (host.fresh(n) for _ in range(3))
        host.block([x, z], host.fresh(2))
        for c in T:
            host.solid((z, c), 1)
        for i, j in M:
            host.solid((A[i], T[j]), 1)
        host.cells.update(zip(A, Y))
        for v in product([0, 1], repeat=n):
            base = host.cells.copy()
            for j, bit in enumerate(v):
                if bit:
                    assert active(base) == active(base | {(x, T[j])}) & base
                    base.add((x, T[j]))
            for u in product([0, 1], repeat=n):
                cells = base.copy()
                result = False
                for i, bit in enumerate(u):
                    if bit:
                        post = cells | {(x, Y[i])}
                        changed = (active(post) & cells) - active(cells)
                        assert changed == ({(A[i], Y[i])} if any(v[j] and (i,j) in M for j in range(n)) else set())
                        if changed:
                            result = True
                            break
                        cells = post
                assert result == any(u[i] and v[j] for i, j in M)
                tests += 1
    print('PASS.', n, tests)


if __name__ == '__main__':
    test(1)
    test(2)
    test(3)
