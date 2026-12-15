"""Build physical signed graphs and audit the support conditions in SIGNED.md."""
from collections import defaultdict
from itertools import combinations, product


def pair(a, b):
    assert a != b
    return (a, b) if a < b else (b, a)


class Host:
    def __init__(self, truss, k, r, rings, bans, key):
        self.truss, self.k, self.r = truss, k, r
        self.parent = []
        self.edges, self.neg = set(), set()
        self.rings, self.key = rings, key
        self.bans = list(bans) + [ab for ring in rings for slot in ring
                                  for ab in combinations(slot, 2)]
        self.units = [a for ring in rings for slot in ring for a in slot]
        self.gifts = []
        self.stars = []
        self.packs, self.taps = {}, {}
        self.seams = {}
        self.demand = defaultdict(int)
        for a, b in self.bans:
            self.demand[a] += 1
            self.demand[b] += (r+1) * (2 if truss else 1)
        for i, ring in enumerate(rings):
            for j, slot in enumerate(ring):
                for a in slot:
                    left, right = (i, j), (i, (j+1) % len(ring))
                    self.packs[a], self.taps[a], switch = self.tile(
                        self.demand[a], left, right)
                    if a == key:
                        self.switch = switch
        for a, b in self.bans:
            self.conflict(self.taps[a], self.taps[b])
        assert not any(self.taps.values())
        self.finish(False)
        # Add one poisoned torus/cycle on each object losing a positive witness.
        for x in self.affected:
            pack, taps, glue = self.tile(1 + (r+1) * (2 if truss else 1),
                                         None, None)
            self.conflict(taps, taps)
            if truss:
                for u, v in zip(glue, x):
                    self.merge(u, v)
            else:
                self.merge(glue[0], x)
            self.gifts.append((x, pack))
        self.finish(True)

    def new(self, count):
        a = len(self.parent)
        self.parent.extend(range(a, a+count))
        return list(range(a, a+count))

    def find(self, x):
        if self.parent[x] != x:
            self.parent[x] = self.find(self.parent[x])
        return self.parent[x]

    def merge(self, a, b):
        self.parent[self.find(a)] = self.find(b)

    def tile(self, demand, left, right):
        k, length = self.k, 8 * (demand+2)
        pack = set()

        def connect(A, B):
            for a, b in product(A, B):
                e = pair(a, b)
                self.edges.add(e)
                if self.truss:
                    pack.add(e)
                else:
                    pack.update(e)

        def rim(tag, count):
            if tag is None:
                return self.new(count)
            if tag not in self.seams:
                self.seams[tag] = self.new(count)
            return self.seams[tag]

        if not self.truss:
            rows = [rim(left, 1)] + [self.new((1, 1, k-1, k-1)[i % 4])
                                     for i in range(1, length)]
            rows.append(rows[0] if right is None else rim(right, 1))
            for A, B in zip(rows, rows[1:]):
                connect(A, B)
            return pack, [rows[8*i][0] for i in range(1, demand+1)], pair(
                rows[length-8][0], rows[length-7][0])

        def layer(tag):
            # Four vertex bags, then four circumferential edge bags.
            p = iter(rim(tag, 2*k + 4))
            return [[next(p) for _ in range(s)] for s in (1, k-1, 1, k-1, 1, 1, 1, 1)]
        rows = [layer(left)]
        for i in range(1, length):
            rows.append([self.new(1 if (i+j) % 2 == 0 else k-1) for j in range(4)]
                        + [self.new(1) for _ in range(4)])
        rows.append(rows[0] if right is None else layer(right))
        for i, (A, B) in enumerate(zip(rows, rows[1:])):
            along = [self.new(k-1) for j in range(4)]
            for j in range(4):
                l = (j+1) % 4
                for row in A, B:
                    connect(row[j]+row[l], row[j+4])
                connect(A[j]+B[j], along[j])
                center = self.new(1 if (i+j) % 2 == 0 else k-1)
                connect(center, A[j]+A[l]+B[j]+B[l]+A[j+4]+B[j+4]+along[j]+along[l])
        def mark(i):
            return pair(rows[i][0][0], rows[i][4][0])
        return pack, [mark(8*i) for i in range(1, demand+1)], mark(length-8)

    def conflict(self, centers, leaves):
        a = centers.pop()
        if self.truss:
            u, v = a
            # Switch signs at u before making the quotient.
            self.neg.update(e for e in self.edges if u in e)
            for _ in range(self.r+1):
                b, c = leaves.pop(), leaves.pop()
                self.merge(b[0], u)
                self.merge(c[0], v)
                self.merge(b[1], c[1])
                self.stars.append(frozenset((a, b, c)))
        else:
            for _ in range(self.r+1):
                b = leaves.pop()
                e = pair(a, b)
                assert e not in self.edges
                self.neg.add(e)
                self.edges.add(e)
                self.stars.append(frozenset(e))

    def finish(self, padded):
        def edge(e):
            return pair(*map(self.find, e))
        def obj(x):
            return edge(x) if self.truss else self.find(x)
        def group(X):
            return {obj(x) for x in X}
        edges = set(map(edge, self.edges))
        assert len(edges) == len(self.edges) - (len(self.gifts) if self.truss else 0)
        neg = set(map(edge, self.neg))
        switch = edge(self.switch)
        assert switch not in neg
        packs = {a: group(self.packs[a]) for a in self.units}
        U = set.union(*packs.values())
        P = edges if self.truss else set(map(self.find, range(len(self.parent))))
        pos, bad = defaultdict(list), defaultdict(list)
        affected, triangles = set(), []
        adj = defaultdict(set)
        for x, y in edges:
            adj[x].add(y)
            adj[y].add(x)
        for x, y in edges:
            for z in adj[x] & adj[y]:
                if y < z:
                    triangles.append(frozenset(((x, y), (x, z), (y, z))))
        def register(bucket, face):
            for x in face:
                bucket[x].append(face-{x})
        if self.truss:
            for f in triangles:
                register(bad if len(f & neg) % 2 else pos, f)
                if switch in f:
                    affected.update(f-{switch})
                if not len(f & neg) % 2:
                    x, y, z = set.union(*(set(e) for e in f))
                    assert not (adj[x] & adj[y] & adj[z])
            assert len(affected) == 2*self.k
        else:
            assert not triangles
            for e in edges:
                register(bad if e in neg else pos, frozenset(e))
            affected.update(switch)
            assert all(not any(d <= bad.keys() for d in pos[x]) for x in tuple(bad))
        assert {frozenset(d | {x}) for x in bad for d in bad[x]} == {
            frozenset(group(f)) for f in self.stars}
        if not padded:
            self.affected = affected
            return
        assert self.affected == affected
        # Ordinary peeling in both snapshots, including levels above k.
        for on in (False, True):
            Q = P - ({switch} if self.truss and not on else set())
            def degree(x, T):
                return sum(d <= T and (on or self.truss or d | {x} != set(switch))
                           for d in pos[x])
            assert all(degree(x, Q) >= self.k for x in Q)
            high = {x for x in Q if degree(x, Q) > self.k}
            assert all(degree(x, high) <= self.k for x in high)

        def tight(private, whole, domain):
            # Check the directed implications in both directions on private sites.
            src = next(iter(private))
            deps = {}
            rev = defaultdict(set)
            for x in private:
                active = [d for d in pos[x] if d <= domain]
                assert len(active) == self.k
                deps[x] = set.union(*(set(d) for d in active))
                for y in deps[x]:
                    rev[y].add(x)
            assert set(rev) | private == whole
            for graph in (deps, rev):
                seen, todo = {src}, [src]
                while todo:
                    y = todo.pop()
                    for z in (graph[y] & private) - seen:
                        todo.append(z)
                        seen.add(z)
                assert seen == private

        for anchor, raw in self.gifts:
            pack = group(raw)
            assert pack & U == {anchor}
            tight(pack-{anchor}, pack, P)
            assert any(sum(d <= pack for d in bad[x]) > self.r for x in pack)
        seam = set()
        for ring in self.rings:
            for i, slot in enumerate(ring):
                if len(ring) == 1:
                    assert len(slot) == 1
                    continue
                left = ring[i-1]
                common = packs[slot[0]] & packs[left[0]]
                assert common
                seam |= common
                for a, b in product(left, slot):
                    assert packs[a] & packs[b] == common
                    both = packs[a] | packs[b]
                    for x in common:
                        assert sum(d <= packs[a] for d in pos[x]) < self.k
                        assert sum(d <= both for d in pos[x]) >= self.k
        assert all(not any(d <= seam for d in pos[x]) for x in seam)
        for a in self.units:
            tight(packs[a]-seam, packs[a], U)
        z = switch if self.truss else switch[0]
        assert [a for a in self.units if z in packs[a]] == [self.key]
        # Independent recomputation on all candidate unions.
        # Check support from the private implications above and from seam counts.
        inverted = defaultdict(set)
        for a, pack in packs.items():
            for x in pack:
                inverted[x].add(a)
        assert all(len(a) == 1 for x, a in inverted.items() if x not in seam)
        watched = (set(bad) | seam | {z}) & U
        for bits in product((0, 1), repeat=len(self.units)):
            chosen = {a for a, b in zip(self.units, bits) if b}
            T = {x for x in watched if not inverted[x].isdisjoint(chosen)}
            compatible = not any(a in chosen and b in chosen for a, b in self.bans)
            assert compatible == all(sum(d <= T for d in bad[x]) <= self.r for x in T if x in bad)
            if not compatible:
                continue
            predicted = all(len({len(chosen.intersection(slot)) for slot in ring}) == 1
                            for ring in self.rings)
            def live(x):
                return x in U and not inverted[x].isdisjoint(chosen)
            assert predicted == all(sum(all(live(y) for y in d) for d in pos[x]) >= self.k
                                    for x in T & seam)
            if predicted and self.key in chosen:
                T = set().union(*(packs[a] for a in chosen))
                if not self.truss:
                    assert sum(d <= T and d | {z} != set(switch) for d in pos[z]) < self.k
                else:
                    reduced = T-{z}
                    assert any(sum(d <= reduced for d in pos[y]) < self.k for y in affected)


def main():
    cases = 0
    for truss, k, r in product([False, True], (2, 3, 4, 5), (0, 1, 2)):
        Host(truss, k, r, [[[0], [1, 2], [3, 4]]], [(1, 3), (2, 4)], 0)
        Host(truss, k, r, [[[0]], [[1]], [[2]], [[3], [4, 5], [6]]],
             [(0, 1), (2, 3), (0, 4), (1, 5)], 2)
        cases += 2
    print(f"PASS. {cases} physical signed hosts, k=2..5, r=0..2.")


if __name__ == "__main__":
    main()
