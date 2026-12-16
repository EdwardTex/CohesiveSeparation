"""Check the directed proof on templates and the residual physical arcs."""
from collections import Counter
from itertools import combinations, product, permutations

from causes import cone_input


def degree(arcs, a, b):
    live = {v for e in arcs for v in e}
    while True:
        inc, out = Counter(), Counter()
        for u, v in arcs:
            if u in live and v in live:
                inc[v] += 1
                out[u] += 1
        nxt = {v for v in live if inc[v] >= a and out[v] >= b}
        if nxt == live:
            return live
        live = nxt


def interleaving():
    # All placements of arms from two stars in four ordered pairs.
    for stars in product(range(2), repeat=8):
        groups = {}
        for bits in product(range(2), repeat=4):
            arms = {2*i+b for i, b in enumerate(bits)}
            label = tuple((sum(stars[a] == j for a in arms),
                           sum(a % 2 for a in arms if stars[a] == stars[a ^ 1] == j) % 2)
                          for j in range(2))
            groups.setdefault(label, []).append(arms)
        for choices in groups.values():
            for left, right in permutations(choices, 2):
                for a in left-right:
                    assert any(stars[b] == stars[a] and b//2 != a//2 for b in right-left)


def read(bits):
    d = len(bits)//6
    for i in range(6):
        start = 3*d if i < 3 else 0
        # 0 initial, 1 pending, 2 pending with credit, 3 completed.
        live = {0}
        for j, bit in enumerate(bits[i*d:(i+1)*d]):
            nxt = live.copy() if bits[start+j] else set()
            if bits[start+d+j]:
                if live & {0, 3}:
                    nxt.add(1)
                    if bit:
                        nxt.add(2)
                if 2 in live or (1 in live and bit):
                    nxt.add(3)
            live = nxt
        if 3 in live:
            return True
    return False


def controls():
    d = 9
    for group, skip in product(range(6), range(d)):
        start = 3*d if group < 3 else 0
        data = [group*d+j for j in range(d) if j != skip]
        base = [0]*(6*d)
        for j in range(d):
            base[start+j+d*(j != skip)] = 1
        for chosen in product(range(2), repeat=4):
            pos = base.copy()
            for i, b in enumerate(chosen):
                pos[data[2*i+b]] = 1
            assert read(pos)
        for i in range(4):
            neg = base.copy()
            for j, v in enumerate(data):
                neg[v] = j//2 != i
            assert not read(neg)



def boxes():
    for a, b in product(range(2, 6), repeat=2):
        w = a+b
        arcs = set()
        for h, i in product((0, 2), range(w*w)):
            for j in range(b):
                arcs.add(((h, i), (h+1, (i+j) % w)))
            for j in range(a):
                arcs.add(((h+1, (i+j) % w), (2-h, i)))
        assert len(degree(arcs, a, b)) == 2*w*(w+1)
        assert not degree(arcs, a+1, 0) and not degree(arcs, 0, b+1)


def paley():
    for d in (1, 2, 4):
        points = range(7*d)
        arcs = {(i, j) for i in points for j in points if (j//d-i//d) % 7 in (1, 2, 4)}
        for i, j in arcs:
            assert sum((j, z) in arcs and (z, i) in arcs for z in points) == 2*d
            assert sum(((z, i) in arcs and (z, j) in arcs) or
                       ((i, z) in arcs and (j, z) in arcs) or
                       ((i, z) in arcs and (z, j) in arcs) for z in points) == 3*d
    for s in permutations(range(7), 4):
        assert not all((x*4, y*4) in arcs for x, y in combinations(s, 2))


def cone(m, asks, both):
    cells, z, probe = cone_input([row+[[0]] for row in asks], range(1, m+1))
    x, h = -1, -2
    y = [-10-i for i in range(m)]
    raw = {(j, i) for i, j in cells}
    raw.update((i, h) for i, _ in cells)
    raw.update((h, j) for _, j in cells)
    logic = {e for e in raw if h in e and x not in e}
    for i, j in enumerate(z):
        u = -100-i
        raw.update([(j, x), (x, u), (u, j), (y[i], j)])
        logic.add((j, x))
    # All mutually compatible data vertices, plus extra selector slots.
    sel = [x]+y+[-200, -201, -202]
    extra = set(combinations(sel, 2))
    if both:
        extra |= {(b, a) for a, b in extra}
    keys = {(x, v) for v in y}
    raw |= extra-keys
    assert all((v, u) not in raw | keys for u, v in logic)

    def run(bits, k):
        live = raw | {(x, v) for i, v in enumerate(y) if bits[i]}
        while True:
            adj = {}
            for a, b in live:
                adj.setdefault(a, set()).add(b)
            nxt = live-{(a, b) for a, b in live & logic
                        if sum((c, a) in live for c in adj.get(b, ())) < k}
            if live == nxt:
                return live & logic
            live = nxt

    baseline = run([0]*m, 3)
    for bits in product(range(2), repeat=m):
        assert run(bits, 2) == logic and not run(bits, 4)
        live = run(bits, 3)
        wanted = all(any(bits[j-1] for j in clause) for clause in asks[0])
        assert ((probe, h) in live) == wanted == (live != baseline)


def cut(m, q, both, formula, code, bits):
    # At a selected quota pair, all other private circuits have no offsets.
    # Each wire has three fresh intermediate vertices, forced by indegree one.
    x, output = 'x', 'out'
    y = [('v', i) for i in range(m)]
    budget = {}
    arcs = {(x, y[i]) for i in range(m) if bits[i]}
    arcs.update(combinations(y[:q], 2))
    if both:
        arcs.update((v, u) for u, v in combinations(y[:q], 2))
        arcs.update((v, x) for v in y[:q])
    wires = []

    def wire(a, b):
        chain = [a]+[(len(wires), j) for j in range(3)]+[b]
        wires.append((a, b))
        arcs.update(zip(chain, chain[1:]))
        for z in chain[1:-1]:
            budget[z] = 1

    for i in range(m):
        if i < q and not code[i]:
            continue
        budget[y[i]] = 2+sum(i < q and code[j] and (i != j if both else j < i)
                             for j in range(q))
        wire(output, y[i])
        if i < q:
            wire(y[i], output)
    for j, clause in enumerate(formula):
        node = ('or', j)
        budget[node] = 2
        wire(output, node)
        wire(node, output)
        for i in clause:
            if i < q:
                if code[i]:
                    wire(output, node)
            else:
                wire(y[i], node)
    budget[output] = 1+sum(code)+len(formula)
    wire(output, output)
    live = set(budget) | {x}
    while True:
        inc = Counter(v for u, v in arcs if u in live and v in live)
        nxt = {v for v in live if inc[v] >= budget.get(v, 0)}
        if live == nxt:
            break
        live = nxt
    expected = all(a <= b for a, b in zip(code, bits)) and all(
        any((code[i] if i < q else bits[i]) for i in clause) for clause in formula)
    assert (output in live) == expected == (live != {x}), (q, code, bits, live, expected)
    return expected


if __name__ == '__main__':
    controls()
    interleaving()
    boxes()
    paley()
    for both in (False, True):
        for f in ([[0, 1], [1, 2]], [[0], [2]], [[]]):
            cone(3, [[[i+1 for i in row] for row in f], [], [], []], both)
            for q, bits in product(range(4), product(range(2), repeat=3)):
                hits = [cut(3, q, both, f, code, bits)
                        for code in product(range(2), repeat=q)]
                assert any(hits) == all(any(bits[i] for i in row) for row in f)
    print('PASS. Rail controls, interleaved pairs, rectangle and tournament blocks, cyclic peeling and residual quotas.')
