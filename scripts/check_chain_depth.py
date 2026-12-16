"""Compute optimum depth from truth tables, allowing every threshold at every node."""
from functools import cache
from itertools import product

# Intern subfunctions of successive coordinates. A constant coordinate is dropped.
nodes = [None, None]


@cache
def pack(i, children):
    if len(set(children)) == 1:
        return children[0]
    nodes.append((i, children))
    return len(nodes) - 1


@cache
def questions(f):
    if f < 2:
        return frozenset()
    i, children = nodes[f]
    return frozenset((i, t) for t in range(1, len(children))).union(
        *(questions(c) for c in children))


@cache
def restrict(f, j, t, yes):
    if f < 2:
        return f
    i, children = nodes[f]
    if i == j:
        # Two adjacent values left by a threshold behave as a single bit.
        return pack(i, children[t:] if yes else children[:t])
    if i > j:
        return f
    return pack(i, tuple(restrict(c, j, t, yes) for c in children))


@cache
def depth(f):
    if f < 2:
        return 0
    return 1 + min(max(depth(restrict(f, j, t, y)) for y in (0, 1))
                   for j, t in questions(f))


def check(domains, predicate, expected):
    def table(prefix):
        i = len(prefix)
        if i == len(domains):
            return int(predicate(*prefix))
        return pack(i, tuple(table(prefix + (v,)) for v in range(domains[i])))

    f = table(())
    actual = depth(f)
    assert actual == expected, (actual, expected)
    for row in product(*map(range, domains)):
        if predicate(*row):
            for i, x in enumerate(row):
                if x + 1 < domains[i]:
                    assert predicate(*row[:i], x + 1, *row[i+1:]), row


def terminal(w, p, r, s):
    return (p and r + s >= 3) or (w and r == 2 and s >= 1)


def pair(matrix):
    def f(a, b, t, x, u, p, r, s, *spare):
        if a and b:
            return t >= 1 or any(spare)
        if t != 2:
            return False
        leaf = terminal((a or b) and matrix[2*a+x], p, r, s)
        return (u >= 1 or leaf) if x else (u == 2 and leaf)
    return f


if __name__ == '__main__':
    for won in (0, 1):
        check((2, 3, 3), lambda *z: terminal(won, *z), 4 - won)
    for matrix in product(range(2), repeat=4):
        win = any(all(matrix[2*i:2*i+2]) for i in range(2))
        check((2, 2, 3, 2, 3, 2, 3, 3) + (2,)*5, pair(matrix), 9 - win)
    print('PASS. Monotonicity and exact unrestricted depths for both terminals and 16 games.')
