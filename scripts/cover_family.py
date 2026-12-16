"""Simultaneous receipts. Clause sets are compiled from the original table."""
from itertools import product
from role_product import Rules, Step, Host, Inert


class Cover(Rules):
    def __init__(self, alphabet, quotas, table):
        self.letters = list(alphabet)
        self.need = tuple(quotas)
        self.h = max(quotas)
        self.top = self.need.index(self.h)
        self.roles = range(len(quotas))
        assert len(quotas) >= 2 and min(quotas) >= 1
        self.r = {s: frozenset(table.get(s, ())) for s in product(self.letters, repeat=3)}
        for (a, b, c), js in self.r.items():
            assert js <= set(self.roles) and js == self.r[a, c, b]
        u = self.letters
        while True:
            pairs = list(product(u, repeat=2))
            views = {(a, i): frozenset((b, c) for b, c in pairs if i in self.r[a, b, c])
                     for a in u for i in self.roles}
            new = [a for a in u if all(views[a, i] for i in self.roles)]
            if new == u:
                break
            u = new
        self.u, self.views = u, views
        self.complete = any(len(self.r[s]) == len(quotas) for s in product(u, repeat=3))
        self.local = {}
        for a in u:
            clauses = {views[a, i] for i in self.roles}
            self.local[a] = {p: max((i for i in self.roles if views[a, i] == p),
                                    key=lambda i: self.need[i])
                             for p in clauses if not any(q < p for q in clauses)}
        all_sets = set().union(*self.local.values())
        self.small = {p for p in all_sets if not any(q < p for q in all_sets)}
        self.graph = {(a, i): [] for a in u for i in self.local[a].values()}
        for s, edges in self.graph.items():
            for b, c in sorted(views[s]):
                edges.extend(Step(s, (c, j), b, False) for q, j in self.local[c].items()
                             if (s[0], b) not in q)

    def star_rule(self):
        if not self.u or self.u != self.letters or self.h != 1 or self.complete:
            return False
        if any(set(self.local[a]) != self.small for a in self.u):
            return False
        for b, z in product(self.u, repeat=2):
            if any(((b, c) in p) != ((z, c) in p) for c in self.u for p in self.small):
                if any((a, b) not in p and (a, z) not in p for a in self.u for p in self.small):
                    return False
        return True

    def select(self):
        """Find a controlled segment inside the strict sink component."""
        assert self.u and not self.complete and len(set(self.need)) == 1
        sink = self.sink()
        for s in sorted(sink):
            a = s[0]
            for first in self.graph[s]:
                c, j = first.dst
                b = first.side
                for z in self.letters:
                    if (z, c) in self.views[s]:
                        continue
                    back = (a, z) in self.views[c, j]
                    if back and self.h == 1:
                        continue
                    second = self.graph[c, j][0]
                    return ([first._replace(back=back), second]+self.path(second.dst, s),
                            z, ())
        assert self.h == 1 and self.u == self.letters
        for s in sorted(sink):
            a = s[0]
            for b, c in sorted(self.views[s]):
                v = (a, b)
                for q in sorted(self.small, key=sorted):
                    if v in q or q in self.local[c]:
                        continue
                    t = next(t for t in self.u if q in self.local[t])
                    j = min((j for p, j in self.local[c].items() if v not in p),
                            key=lambda j: len(self.views[c, j]-q))
                    chosen = self.views[c, j]-q
                    assert chosen
                    pads = set()
                    for p in self.local[c]:
                        if not chosen <= p:
                            pads.add(min(p-q-chosen))
                    first = Step(s, (c, j), b, False)
                    second = next(e for e in self.graph[c, j] if (e.side, e.dst[0]) in chosen)
                    return [first, second]+self.path(second.dst, s), Inert(t), sorted(pads)
        assert self.star_rule()
        return None


class CoverHost(Host):
    def node(self, xy, state, slots=1):
        a, i = state
        r = self.rules
        p = r.views[state]
        assert r.local[a][p] == i and slots <= r.need[i]
        e = self.put(xy, a)
        self.pad(xy, min(p), r.need[i]-slots)
        for j in r.roles:
            if r.views[a, j] != p:
                self.pad(xy, min(r.views[a, j]-p), r.need[j])
        return e

    def free(self, xy, a):
        if a not in self.rules.u:
            return self.put(xy, a)
        return self.node(xy, (a, next(iter(self.rules.local[a].values()))), 0)

    def paths(self):
        if not hasattr(self, 'plan'):
            self.plan = self.rules.select()
        walk, z, self.middle_pads = self.plan
        ordinary = [walk[0]._replace(back=False)]+walk[1:]
        return walk[0].src, walk, z, ordinary*2

    def wire(self, source, target, steps, edit=None):
        super().wire(source, target, steps, edit)
        if edit is not None and isinstance(edit[1], Inert):
            assert len(self.tags) == 1
            for recipe in self.middle_pads:
                self.pad(self.edits[edit[0]][:2], recipe)

    def circuit(self, dag, mode='raw', copies=0):
        """Topological constants or (operation, left, right). Raw reads negated output."""
        r = self.rules
        assert r.u and not r.complete and mode in ('raw', 'feedback', 'designated')
        if mode == 'feedback':
            start, _, _, ordinary = self.paths()
        else:
            start = min(r.sink())
            step = r.graph[start][0]
            ordinary = [step]+r.path(step.dst, start)
        a, _ = start

        def port(slots=1):
            e = self.new(), self.new()
            self.node(e, start, slots)
            return e

        def line(source, target, state=start):
            self.wire(source, target, r.path(state, start)+ordinary*6)

        root = port()
        gates = [port() for _ in dag]
        self.probe = (*(gates[-1] if mode == 'designated' else root), a)
        if mode == 'feedback':
            self.controlled(root, gates[-1], 0)
        else:
            if mode == 'raw':
                line(root, gates[-1])
            b, c, z = next((b, c, z) for b, c, z in r.cuts(start) if z in r.u)
            w = self.new()
            self.flip(0, root[0], w, b, z)
            self.protect(root[1], w, c)
            self.tags = tuple(range(copies+1))
            self.clone(0)
        for idx, op in enumerate(dag):
            gate = gates[idx]
            if isinstance(op, bool):
                if op:
                    if mode == 'raw':
                        self.pad(gate, min(r.views[start]))
                    else:
                        line(gate, root)
                continue
            name, left, right = op
            assert left < idx and right < idx
            if name == 'or':
                line(gate, gates[left])
                line(gate, gates[right])
            else:
                assert name == 'and'
                b, c = min(r.views[start])
                w = self.new()
                for x, child, u, v in zip(gate, (left, right), (b, c), (c, b)):
                    j = next(j for p, j in r.local[u].items() if (a, v) not in p)
                    self.node((x, w), (u, j))
                    line((x, w), gates[child], (u, j))

    def common_product(self, matrix):
        """Unit branch with a common family. Both sides lack the same clause."""
        r = self.rules
        assert r.star_rule()
        s = min(r.sink())
        p = r.views[s]
        b, c, w = next(r.cuts(s))
        center = self.new()
        ports = {k: self.new() for ij in matrix for k in enumerate(ij)}
        for key, x in ports.items():
            self.put((x, center), w)
            self.edits[key] = self.node((x, center), (b, r.local[b][p]))
        for i, j in matrix:
            self.protect(ports[0, i], ports[1, j], c)
