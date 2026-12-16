"""Rank five with arbitrary simultaneous simplex completions."""
from blend import Host, compile_gates, subsets
from five import decide


def locked(edit, birth, old):
    """Exactly one common backup choice on every old facet of this birth."""
    tags = [{next(iter(s-e)) for s in old if e < s}
            for e in subsets(birth, 5) if e != edit]
    assert len(tags) == 5 and all(tags), "old participation must be frozen"
    return len(set.union(*tags)) == 1


def predict(before, edit, births, old, fixed=()):
    """Return new membership, truncated promotion count, and local table if small.

    All old simplices are supplied as a collection. 'fixed' is only used in
    compressed network tests. Explicit records need no extra contacts.
    """
    union = set(before)
    for birth in births:
        if locked(edit, birth, old):
            raise ValueError("shared unique backup outside the local theorem")
        alive, _, _ = decide(before, edit, birth, old, fixed)
        if alive:
            union.update(subsets(birth, 5))
    cap = min(3, len(union-before-{edit}))
    return edit in union, cap, union if cap < 3 else None


def terminal(a, c, fresh):
    pts = fresh(2)+[a, c]+fresh(4)
    X = frozenset(pts)
    top = X-{pts[7]}
    E = frozenset(pts[:5])
    side = X-{pts[0], pts[1]}
    blocks = [top-{i} for i in pts[:7]]
    data = set(subsets(top, 5)) | set(subsets(side, 5))
    active = set().union(*(set(subsets(s, 5)) for s in [*blocks[4:7], side]))
    return E, blocks[6], top, side, data, active


class LossHost(Host):
    """A leaf with one maximal birth, five losses and a two-point return."""

    def __init__(self, free, lines, readers):
        n = len(free)
        self.readers = readers
        self.arcs = lines+[(x, 0, n+i) for i, x in enumerate(readers)]
        super().__init__(5, free+[set() for _ in readers], self.arcs)
        self.sites = {}
        for i, x in enumerate(readers):
            q = sorted(set().union(*self.main[n+i]))
            site = terminal(q[0], q[2], self.fresh)
            self.sites[x] = site
            self.main[n+i] = site[4]

    def records(self, on):
        return super().records(())-{v[0] for x, v in self.sites.items() if x not in on}


def compile_loss(p, system, goal, inputs, copies=0):
    from check_keyed import compile_system

    assert p == 5
    demands, links, controls, objects = compile_system(system, goal, inputs)
    echoes = list(range(len(demands), len(demands)+copies))
    demands.extend([1]*copies)
    links.extend((x, controls[0]) for x in echoes)
    free, lines, readers = compile_gates(demands, links, controls, direct=True)
    return LossHost(free, lines, readers), objects, echoes
