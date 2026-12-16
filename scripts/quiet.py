"""One private terminal per reader, with no autonomous joint activation."""
from blend import Host, subsets


def terminal(p, a, c, fresh):
    """Return E, B, F, G, the backup simplices and the ordered points of B."""
    assert p >= 6
    points = [a, c] + fresh(p-1)
    B = frozenset(points)
    z = points[-1]
    E = B-{z}
    H = frozenset([a, c, z])
    sizes = {6: [4, 2], 7: [2, 2, 3]}.get(p, [2]*(p//2)+[1]*(p % 2))
    tags = fresh(len(sizes))
    leaves = [v for v, n in zip(tags, sizes) for _ in range(n)]
    backups = [B-{i} | {v} for i, v in zip(points, leaves)]

    def side(pair):
        base = H | set(pair) | set(tags)
        return base | set(fresh(p+1-len(base)))

    return E, B, side(points[2:4]), side(points[4:6]), backups, points


def six_completion(site):
    """Complete two more simplices and cover rank four with three inert records."""
    E, B, F, G, _, pts = site
    X = B | F | G
    assert len(X) == 9 and len(E) == 6
    extra = [X-{pts[1], pts[i]} for i in (2, 3)]
    inert = {X-{pts[0], pts[i], pts[6]} for i in (1, 2, 3)}
    return inert.union(*(set(subsets(s, 6)) for s in extra))


class QuietHost(Host):
    """Ordinary gate network. Input readers ask their own terminal directly."""

    def __init__(self, p, free, lines, readers):
        assert len(set(readers)) == len(readers)
        n = len(free)
        self.readers = readers
        self.arcs = lines+[(x, 0, n+i) for i, x in enumerate(readers)]
        super().__init__(p, free+[set() for _ in readers], self.arcs)
        self.sites = {}
        self.backups = set()
        for i, x in enumerate(readers):
            # Replace the dummy sink and reuse only its two receiving points.
            q = sorted(set().union(*self.main[n+i]))
            self.sites[x] = terminal(p, q[0], q[2], self.fresh)
            E, B, F, G, copies, _ = self.sites[x]
            block = set().union(*(set(subsets(s, p)) for s in (B, F, G)))
            self.main[n+i] = block
            for s in copies:
                self.backups.update(subsets(s, p))
            if p == 6:
                self.backups.update(six_completion(self.sites[x]))
            assert E not in self.backups

    def records(self, on):
        return ((super().records(()) | self.backups)
                - {v[0] for x, v in self.sites.items() if x not in on})

    def expected_records(self, live, on):
        n = self.wires-len(self.readers)
        sinks = {n+i for i, x in enumerate(self.readers) if x in live and x in on}
        return self.expected(live | sinks, range(len(self.arcs)), self.arcs)


def compile_keyed(p, system, goal, inputs, copies=0):
    """Return physical records, source-object gate indices and output copies."""
    from blend import compile_gates
    from check_keyed import compile_system

    demands, links, controls, objects = compile_system(system, goal, inputs)
    echoes = list(range(len(demands), len(demands)+copies))
    demands.extend([1]*copies)
    links.extend((x, controls[0]) for x in echoes)
    free, lines, readers = compile_gates(demands, links, controls, direct=True)
    return QuietHost(p, free, lines, readers), objects, echoes
