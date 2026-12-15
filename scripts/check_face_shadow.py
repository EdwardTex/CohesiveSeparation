"""Recover cliques from p-records. Check the shadow, the product and rank isolation."""
from collections import defaultdict
from itertools import count, product
from math import comb, prod

from check_caps import triangle_motifs
from check_face_branch import peel, subsets
from check_hub_truss import Host


def cliques(records, p, s):
    # Enumerate each clique once, extending only by a new largest point.
    links = defaultdict(set)
    for edge in records:
        for v in edge:
            links[edge-{v}].add(v)
    levels = {p: records}
    for j in range(p+1, s+2):
        out = set()
        for w in levels[j-1]:
            possible = set.intersection(*(links[z] for z in subsets(w, p-1)))
            out.update(w | {v} for v in possible if v > max(w))
        levels[j] = out
    return levels


def shadow():
    # All 3-graphs on 5 points with the edit present.
    e = frozenset(range(3))
    other = list(set(subsets(range(5), 3))-{e})
    trimmed = 0
    for mask in range(1 << len(other)):
        records = {e} | {a for i, a in enumerate(other) if mask >> i & 1}
        old = set().union(*cliques(records, 3, 5).values())
        for anchor in (e, e | {3}):
            reduced = {a for a in records if a | anchor in old}
            after = set().union(*cliques(reduced, 3, 5).values())
            assert after == {w for w in old if w | anchor in old}
            maxima = {w for w in after if not any(w < t for t in after)}
            assert maxima == {w for w in old if anchor <= w and not any(w < t for t in old)}
            trimmed += after != old
    return trimmed


def product_site(p, r, q):
    # Link is a join of simplex boundaries, with q-1 compulsory points.
    e = frozenset(range(p))
    ids = count(p)
    fixed = e | frozenset(next(ids) for _ in range(q-1))
    u, a = divmod(r+1-p, p-1)
    sizes = [p]*u + ([a+1] if a else [])
    groups = [frozenset(next(ids) for _ in range(n)) for n in sizes]
    tops = {fixed.union(*groups)-set(z) for z in product(*groups)}
    assert len(tops) == prod(sizes)
    return e, tops, ids


def profile(p, r, q):
    u, a = divmod(r+1-p, p-1)
    coeff = [comb(q-1, i) for i in range(q)]
    for size in [p]*u+([a+1] if a else []):
        out = [0]*(len(coeff)+size-1)
        for i, n in enumerate(coeff):
            for j in range(size):
                out[i+j] += n*comb(size, j)
        coeff = out
    return coeff


def product_checks():
    cases = 0
    for p in (2, 3, 4, 5):
        for r in range(p, p+5):
            for q in (1, 2, 3):
                e, tops, _ = product_site(p, r, q)
                records = {y for w in tops for y in subsets(w, p)}
                layers = cliques(records, p, r+q)
                assert not layers[r+q+1] and layers[r+q] == tops
                for j, n in enumerate(profile(p, r, q)):
                    assert sum(e <= f for f in layers[p+j]) == n
                for layer in layers.values():
                    assert all(any(f <= w for w in tops) for f in layer if e <= f)
                used = {x for w in tops for x in subsets(w, r) if e <= x}
                assert min(sum(x <= w for w in tops) for x in used) == 2
                cases += 1
    return cases


class HostFaces:
    def __init__(self, p, s, ids):
        self.p, self.s, self.ids = p, s, ids
        self.records = set()

    def add(self, w):
        self.records.update(subsets(w, self.p))

    def extend(self, z):
        w = z | frozenset(next(self.ids) for _ in range(self.s-len(z)))
        self.add(w)
        return w

    def block(self, z, j, level):
        # Use balanced parts. A private i-face gets exactly m^(j-i) supports.
        m = 1
        while m**(j-len(z)) < level:
            m += 1
        parts = [[v]+[next(self.ids) for _ in range(m-1)] for v in z]
        parts += [[next(self.ids) for _ in range(m)] for _ in range(j-len(z))]
        for choices in product(*parts):
            self.add(choices)

    def backup(self, e, w):
        for x in e:
            self.extend(w-{x})

    def layers(self, off):
        layers = cliques(self.records-set(off), self.p, self.s)
        assert not layers.pop(self.s+1)
        return layers

    def guard(self, r, keys):
        # Tighten each ceiling by peeling the all-on graph first.
        for j in range(self.s, self.p-1, -1):
            for i in range((r if j == self.s else j)-1, 0, -1):
                tops = self.layers([])[j]
                table, _ = peel(tops, i)
                bound = max(table.values())
                affected = {x for w in tops if any(e <= w for e in keys)
                            for x in subsets(w, i) if not any(e <= x for e in keys)}
                for x in affected:
                    self.block(x, j, bound)

    def audit(self, r, keys, born, expect):
        tables = {}
        for step in range(len(keys)+1):
            layers = self.layers(keys[step:])
            if step:
                key = keys[step-1]
                added = layers[self.s]-before[self.s]
                assert len(added) == born
                assert all(any(f <= w for w in added) for l in layers.values()
                           for f in l if key <= f)
                assert all(any(w-{v} < t for t in before[self.s]) for w in added for v in key)
            for j, layer in layers.items():
                for i in range(1, j):
                    table, _ = peel(layer, i)
                    if step:
                        prev = tables[i, j]
                        assert all(table[x] >= v for x, v in prev.items())
                        gains = {x for x, value in table.items() if not key <= x
                                 and value > prev.get(x, 0)}
                        if (i, j) == (r, self.s):
                            expect(step, table, gains)
                        else:
                            assert not gains, (self.p, r, self.s, i, j, len(gains))
                    tables[i, j] = table
            before = layers
        return len(self.records)


def core_host(p, s, k):
    # A mutual dependency. Only the second insertion can make the system live.
    h = Host([[[1]], [[0]]])
    index = {edge: i for i, edge in enumerate(sorted(h.edges))}
    g = HostFaces(p, s, count(len(index)))
    triangles = list(triangle_motifs(h.edges))
    sites = {edge: next(t for t in triangles if edge in t) for edge in h.switch}
    keys = {}
    for tri in triangles:
        logical = frozenset(index[e] for e in tri)
        w = g.extend(logical)
        for v in w-logical:
            g.block(frozenset([v]), s, k)
        for edge, selected in sites.items():
            if tri == selected:
                key = frozenset(sorted(logical)[:2])
                key |= frozenset(sorted(w-key)[:p-2])
                keys[edge] = key
                g.backup(key, w)
    for x in index.values():
        for _ in range(k-2):
            w = g.extend(frozenset([x]))
            for v in w-{x}:
                g.block(frozenset([v]), s, k)
    controls = [keys[e] for e in h.switch]
    g.guard(1, controls)

    def expect(step, table, gains):
        probe = frozenset([index[h.probe[0]]])
        assert table[probe] == k-1+(step == 2)
        assert bool(gains) == (step == 2)

    return g.audit(1, controls, 1, expect)


def switch_site(p, r, q, ready):
    e, tops, ids = product_site(p, r, q)
    g = HostFaces(p, r+q, ids)
    old = {x for w in tops for x in subsets(w, r) if not e <= x}
    t = next(x for x in old if sum(x <= w for w in tops) == 1)
    for w in tops:
        g.add(w)
        g.backup(e, w)
    for x in old-{t}:
        g.block(x, r+q, 2)
    wire = g.extend(t)
    missing = next(z for z in subsets(wire, r) if z != t)
    for z in subsets(wire, r):
        if z != t and (ready or z != missing):
            g.block(z, r+q, 2)
    g.guard(r, [e])

    def expect(step, table, gains):
        assert table[t] == 1+ready
        assert gains == ({t} if ready else set())

    return g.audit(r, [e], len(tops), expect)


if __name__ == '__main__':
    print('PASS.', shadow(), 'nontrivial restrictions and', product_checks(), 'rank products.')
    for case in [(2, 3, 2), (2, 3, 3), (3, 3, 2), (3, 4, 2), (4, 4, 2)]:
        print('PASS. Core', case, core_host(*case), 'records, all other ranks frozen.')
    for case in [(2, 2, 1), (2, 2, 2), (3, 3, 1), (3, 4, 1)]:
        sizes = [switch_site(*case, ready) for ready in (False, True)]
        print('PASS. Port', case, sizes, 'records, disabled and enabled.')
