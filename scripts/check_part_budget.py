"""Physical switches at the multipartite birth minimum. No supplied clique tables."""
from itertools import combinations, product

from check_face_branch import peel, subsets
from check_one_birth import Graph, cliques, neighbors
from check_parts import core, edge, truss


A, B, C, D = range(4)


class Host(Graph):
    def __init__(self, t, count, clauses):
        # An alternative has two inputs. None denotes its own physical switch.
        self.p = len(t)
        assert min(t) > 0 and t[D] == max(t[2:])
        self.colors, self.edges, self.keys = [], set(), []
        self.blocks, self.faces = [], []
        self.signals, self.blocked = set(), set()
        gates = [(self.point(A), self.point(B)) for _ in range(count)]
        self.gates = set(gates)
        for g in gates:
            self.signal(t, g, [C])
        for i, left, right in clauses:
            assert left != i and right != i
            a, b = gates[i]
            z = self.point(C)
            self.join({a, b, z})
            if left is None:
                y, h = self.switch(t)
                self.strip(t, z, a, B, y, h)
            else:
                x, y = gates[left]
                self.strip(t, a, z, B, y, x)
            x, y = gates[right]
            self.strip(t, b, z, A, x, y)
        self.base = self.edges.copy()
        self.fixed = self.base-self.signals-self.blocked
        assert not self.blocked & self.signals
        for f in sorted(self.fixed):
            self.block(frozenset(f), t)
        m = max(2, max(t))
        for f in sorted(self.base):
            for j, k in enumerate(t):
                if k > 1:
                    self.block(frozenset(f), tuple(k-1 if i == j else m for i in range(self.p)))

    def signal(self, t, ends, reserved):
        pair = edge(*ends)
        assert pair not in self.signals
        self.signals.add(pair)
        self.edges.add(pair)
        for j, k in enumerate(t):
            if j not in [self.colors[v] for v in ends]:
                for _ in range(k-reserved.count(j)):
                    self.join({*ends, self.point(j)})

    def strip(self, t, a, b, other, u, v):
        colors = [self.colors[a], self.colors[b], D, other]
        path = [a, b] + [self.point(colors[i % 4]) for i in range(2, 7)] + [u, v]
        assert [self.colors[w] for w in path] == (colors*3)[:9]
        for i in range(7):
            self.edges.add(edge(path[i], path[i+2]))
            self.signal(t, path[i:i+2], [colors[(i-1) % 4], colors[(i+2) % 4]])

    def switch(self, t):
        x, y, h = self.point(A), self.point(B), self.point(C)
        self.keys.append(edge(x, y))
        groups = []
        for s in range(max(2, t[D])):
            group = {self.point(j) for j in range(2, self.p)
                     if s < t[j] and (s or j != C) and (j != D or t[D] > 1)}
            # Separate D from the group containing the anchor h at level one.
            if t[D] == 1 and s:
                group.add(self.point(D))
            if s == 0:
                group.add(h)
            groups.append(frozenset(group | {x, y}))
            u, v = self.point(A), self.point(B)
            self.join(group | {x, v})
            self.join(group | {u, y})
            self.blocked.update([edge(x, v), edge(u, y)])
        self.faces.append(set(groups))
        self.signal(t, [y, h], [A, D]+[self.colors[z] for z in groups[0]-{x, y, h}])
        return y, h

    def block(self, f, profile):
        used = {self.colors[x] for x in f}
        points = f | {self.point(i) for i, n in enumerate(profile)
                      for _ in range(n-int(i in used))}
        self.join(points)
        self.blocks.append((profile, {edge(x, y) for x, y in combinations(points, 2)
                                      if self.colors[x] != self.colors[y]}))

    def table(self, u, t, opened):
        # Reconstruct the whole pre-edit table without running peeling.
        live = set()
        for profile, edges in self.blocks:
            if all(x <= y for x, y in zip(u, profile)):
                live.update(edges)
        if u != t and live and all(x <= y for x, y in zip(u[2:], t[2:])):
            live.update(opened)
        return live

    def opened(self):
        return self.edges | set(self.keys)

    def scalar_guards(self):
        # In tests tighten ceilings by peeling the fully enabled graph.
        # Blocks along old edges have only one D vertex.
        p = self.p
        top = cliques(self.colors, self.opened(), p)
        width = 2
        for i in (1, 2):
            k = max(peel(top, i)[0].values())
            while width**(p-i-1) < k:
                width += 1
        if top and any(len(w) == p for groups in self.faces for w in groups):
            for f in sorted(self.base):
                self.block(frozenset(f), tuple(1 if i == D else width for i in range(p)))
        for j in range(p-1, 1, -1):
            for i in range(j-1, 0, -1):
                top = cliques(self.colors, self.opened(), j)
                k = max(peel(top, i)[0].values())
                width = 1
                while width**(j-i) < k:
                    width += 1
                touched = {f for groups in self.faces for w in groups if len(w) >= j
                           for f in subsets(w, i) if not any(set(e) <= f for e in self.keys)}
                for f in touched:
                    colors = {self.colors[v] for v in f}
                    colors.update(sorted(set(range(p))-colors)[:j-i])
                    self.block(f, tuple(width if z in colors else 0 for z in range(p)))

    def core_guards(self):
        p = self.p
        width = 1
        for i in range(p):
            while core(self.colors, self.opened(),
                       tuple(width+1 if j == i else 1 for j in range(p))):
                width += 1
        for v in range(len(self.colors)):
            l, r = [], []
            for j in range(p):
                l += [v] if self.colors[v] == j else []
                l += [self.point(j) for _ in range(width-int(self.colors[v] == j))]
                r += [self.point(j) for _ in range(width)]
            self.edges.update(edge(x, y) for x in l for y in r if self.colors[x] != self.colors[y])
        return width


def births(h, graph, key, groups):
    x, y = key
    adj = neighbors(h.colors, graph)
    common = adj[x] & adj[y]
    # Directly enumerate all cliques in the common neighborhood.
    local = {f for n in range(len(common)+1) for f in subsets(common, n)
             if all(edge(a, b) in graph for a, b in combinations(f, 2))}
    actual = {f | {x, y} for f in local if not any(f < g for g in local)}
    assert actual == groups
    for w in actual:
        for z in key:
            assert set.intersection(*(adj[v] for v in w-{z}))-{z}


def check(t, bit, stream=False, scalar=False, full=False):
    if stream:
        clauses = [(0, None, 1), (1, None, 2), (2, None, 0)]
        if not bit:
            clauses[2] = (2, None, 3)
        h = Host(t, 3 if bit else 4, clauses)
        h.keys.reverse()
        h.faces.reverse()
    else:
        clauses = [(0, None, 1), (1, 0, 0)] if bit else [(0, None, 1)]
        h = Host(t, 2, clauses)
    if scalar:
        h.scalar_guards()
        width = h.core_guards()
    pre = h.edges
    for index, (key, groups) in enumerate(zip(h.keys, h.faces)):
        assert len(groups) == max(2, t[D])
        births(h, pre, key, groups)
        post = pre | {key}
        old, new = truss(h.colors, pre), truss(h.colors, post)
        before, after = old(t), new(t)
        assert h.fixed <= before and not h.blocked & after
        assert before == h.table(t, t, h.keys[:index])
        expected = bit and index == len(h.keys)-1
        assert not (before & h.signals)
        assert after & h.signals == (h.signals if expected else set())
        assert (key in after) == bool(expected)
        gains = h.signals | set(h.keys[:index]) if expected else set()
        assert (after & pre)-before == gains
        m = max(2, max(t))
        if full:
            vectors = product(*(range(1, m+2) for _ in t))
        else:
            # Vary each demand below, at and above the target, with
            # additional incomparable vectors on every pair of parts.
            vectors = {tuple(v if j == i else k for j, k in enumerate(t))
                       for i in range(len(t)) for v in {1, t[i]+1, m+1}}
            vectors |= {tuple(1 if i == a else m if i == b else k for i, k in enumerate(t))
                        for a in range(len(t)) for b in range(len(t)) if a != b}
        for u in vectors:
            if u != t:
                assert new(u) & pre == old(u) == h.table(u, t, h.keys[:index]), (t, u)
        if scalar:
            for j in range(2, h.p+1):
                f, g = [cliques(h.colors, graph, j) for graph in (pre, post)]
                for i in range(1, j):
                    a, b = [peel(w, i)[0] for w in (f, g)]
                    assert all(a.get(x, 0) == k for x, k in b.items() if not set(key) <= x)
            for j in range(h.p):
                u = tuple(1 if j != i else width+1 for i in range(h.p))
                assert not core(h.colors, post, u)
            assert len(core(h.colors, pre, (width,)*h.p)) == len(h.colors)
        pre = post
    print('PASS.', t, 'output', bit, len(h.keys), 'updates,', len(pre), 'edges',
          'with all scalar ranks and Core guards' if scalar else '')


def alternatives():
    # Several clauses can share an output and an input. Compare with
    # a separate greatest fixed point calculation on all 8 bit strings.
    clauses = [(0, 1, 2), (0, 3, 4), (1, None, 0), (2, None, 0), (3, None, 0),
               (4, 1, 1), (4, 2, 2)]
    t = (1, 1, 1, 1)
    h = Host(t, 5, clauses)
    for bits in product((0, 1), repeat=3):
        live = set(range(5))
        while True:
            flags = iter(bits)
            nxt = set()
            for i, l, r in clauses:
                left = next(flags) if l is None else l in live
                if left and r in live:
                    nxt.add(i)
            if nxt == live:
                break
            live = nxt
        actual = truss(h.colors, h.edges | {k for k, b in zip(h.keys, bits) if b})(t)
        assert actual & h.gates == {gate for i, gate in enumerate(sorted(h.gates)) if i in live}
    print('PASS. Parallel clauses and all eight assignments of three independent switches.')


def rank_three():
    # The edit link has three parts with two points each. A surviving
    # new triple corresponds to a vertex of the link. Test the product
    # bound even when the link has short maximal cliques.
    colors = [i//2 for i in range(6)]
    pairs = [(i, j) for i, j in combinations(range(6), 2) if colors[i] != colors[j]]
    for mask in range(1 << len(pairs)):
        graph = {e for i, e in enumerate(pairs) if mask >> i & 1}
        levels = [cliques(colors, graph, i) for i in (1, 2, 3)]
        births = len(levels[2])
        for lower, upper in zip(levels, levels[1:]):
            births += sum(not any(x < y for y in upper) for x in lower)
        for t in product((1, 2), repeat=3):
            if core(colors, graph, t):
                a, b, _ = sorted(t, reverse=True)
                assert births >= a*b
    print('PASS. Product bound on all 4096 tripartite links and eight positive profiles.')


if __name__ == '__main__':
    alternatives()
    rank_three()
    for bit in (0, 1):
        check((1, 1, 1, 1), bit, full=True)
        check((1, 1, 1, 1), bit, scalar=True)
        check((2, 1, 1, 1), bit)
        check((1, 1, 1, 2), bit, scalar=True)
        check((2, 2, 2, 2), bit, stream=True)
        check((1, 1, 1, 3), bit)
        check((1, 2, 2, 2, 1), bit)
