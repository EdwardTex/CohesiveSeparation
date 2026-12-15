"""Physical p-edge inputs for the sharp facet budget and port reduction."""
from collections import defaultdict
from itertools import combinations, count, product
from math import comb
from sys import argv

from check_caps import labels


def subsets(face, k):
    return map(frozenset, combinations(face, k))


def build(p, r, s, vertices, fixed, switches, threshold=4, extra=0):
    assert 2 <= p <= s and 1 <= r < s
    fresh = count(len(vertices))
    names = lambda k: frozenset(next(fresh) for _ in range(k))
    c = names(r-1)
    d = frozenset(sorted(c)[:p-2])
    pad = max(1, p-r)+extra
    m = s+1
    while comb(m-r, s-r) < max(pad+4, p+1, threshold):
        m += 1
    ports = {c | {v} for v in vertices}
    toggles, blocks = [], []
    small = [c | {x, y} | names(s-r-1) for x, y in fixed]
    used = set()
    for key in switches:
        assert len(key) == (1 if p > r else 2)
        assert not used.intersection(key)
        used.update(key)
        e = d | set(key) | names(p-len(d)-len(key))
        toggles.append(e)
        w = c | e | names(s-len(c | e))
        small.append(w)
        for a in e:
            small.append((w-{a}) | names(1))
        for i in c-d:
            wing = (w-{i}) | names(m-s+1)
            blocks.append(wing)
            for a in e:
                blocks.append((wing-{a}) | names(1))
    for v in vertices:
        for _ in range(extra if v in used else pad):
            small.append(c | {v} | names(s-r))
    for t in set().union(*(set(subsets(w, r)) for w in small)):
        if t not in ports and not any(e <= t for e in toggles):
            blocks.append(t | names(m-r))
    edges = set().union(*(set(subsets(b, p)) for b in blocks+small))
    return edges-set(toggles), toggles, c, comb(m-r, s-r)


def read(edges, p, r, s, edit=None):
    # Only the p-edges are visible. The pair shadow prunes the search,
    # and every extension must also pass the actual hyperedge test.
    adj = defaultdict(set)
    for e in edges:
        for v in e:
            adj[v].update(e-{v})

    def valid(a):
        return all(e in edges for e in subsets(a, p))

    def search(a, pool, size):
        if len(a) == size:
            yield a
            return
        while pool and len(a)+len(pool) >= size:
            x = pool.pop()
            if valid(a | {x}):
                yield from search(a | {x}, pool & adj[x], size)

    def extensions(a):
        return {v for v in set.intersection(*(adj[x] for x in a)) if valid(a | {v})}

    def maximal(a, pool):
        if not pool:
            if not extensions(a):
                yield a
            return
        while pool:
            x = pool.pop()
            b = a | {x}
            yield from maximal(b, {v for v in pool & adj[x] if valid(b | {v})})

    if edit:
        born = list(maximal(edit, extensions(edit)))
        assert len(born) == max(1, r-p+2)
        assert all(extensions(f-{x})-{x} for f in born for x in edit)
    # For r<p, unsupported r-sets may even lie outside the pair shadow.
    # Store only positive levels. Every port has permanent support.
    motifs = [set(subsets(w, r)) for w in search(frozenset(), set(adj), s)]
    return labels(set().union(*motifs), motifs)


def simulate(p, r, s, n, fixed, switches, threshold=4, extra=0):
    vs = set(range(n))
    edges, toggles, c, cap = build(p, r, s, vs, fixed, switches, threshold, extra)
    ports = {c | {v} for v in vs}
    last = None
    for t in range(len(toggles)+1):
        edit = toggles[t-1] if t else None
        if edit:
            edges.add(edit)
        level = read(edges, p, r, s, edit)
        core = labels(vs, map(set, fixed+switches[:t]))
        assert all(level[c | {v}] == max(1, p-r)+extra+core[v] for v in vs)
        assert all(k == cap for u, k in level.items() if u not in ports)
        if last:
            assert {a for a in last if level[a] != last[a]} == {
                c | {v} for v in vs if core[v] != previous[v]}
        last, previous = level, core
    return sum(k >= threshold for k in level.values()) - len(level.keys()-ports)


def main():
    cases = 0
    for r in range(2, 6 if "--full" in argv else 5):
        for p in range(2, r+1):
            for s in (r+1, r+2):
                full = list(product(range(3), range(3, 6)))
                fixed = [e for e in full if e[1]-e[0] != 3]
                switches = [e for e in full if e not in fixed]
                assert simulate(p, r, s, 6, fixed, switches) == 6
                assert simulate(p, r, s, 6, fixed[1:], switches) == 0
                cases += 2
    # A unary witness switches on the middle of a length-two path.
    for r in range(1, 4 if "--full" in argv else 3):
        for p in (r+1, r+2, r+3):
            for s in (p, p+1):
                fixed = [(i, j) for i in range(3) for j in range(3, 6) if j-i != 3]
                fixed += [(i, i+6) for i in range(3)] + [(i+3, i+6) for i in range(3)]
                switches = [(i,) for i in range(6, 9)]
                assert simulate(p, r, s, 9, fixed, switches, p-r+3) == 9
                assert simulate(p, r, s, 9, fixed[1:], switches, p-r+3) == 0
                cases += 2
                if (p, r, s) == (3, 1, 3):
                    assert simulate(p, r, s, 9, fixed, switches, p-r+6, extra=3) == 9
    assert simulate(2, 2, 3, 6, [(x, y) for x in range(3) for y in range(3, 6)
                              if x+3 != y], [(0, 3), (1, 4), (2, 5)], 7, extra=3) == 6
    print('PASS. Three extra permanent witnesses for both switch types.')
    # The designated single-edit test uses two copies of each vertex
    # and a 6-regular permanent component. One missing base edge
    # collapses the entire doubled K3,3.
    for positive in (False, True):
        double = list(product(range(6), range(6, 12)))
        if not positive:
            double = [(x, y) for x, y in double if x >= 2 or y >= 8]
        test = [(0, 24)]+[(x, 24) for x in range(12, 16)]
        fixed = double + list(product(range(12, 18), range(18, 24))) + test
        for p, r, s in [(2, 2, 3), (3, 3, 5)]:
            assert simulate(p, r, s, 25, fixed, [(16, 24)], 7) == (25 if positive else 12)
        for p, r, s in [(2, 1, 2), (4, 2, 4)]:
            assert simulate(p, r, s, 25, fixed, [(24,)], p-r+6) == (25 if positive else 12)
    print('PASS. Eight single-edit hosts for the designated test.')
    print('PASS.', cases, 'physical hosts,', cases*3, 'edits with exact birth budgets and no losses.')


if __name__ == '__main__':
    main()
