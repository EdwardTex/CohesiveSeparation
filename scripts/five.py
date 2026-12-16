"""Rank-five input terminals, one final query and the old-table decision."""
from itertools import combinations

from blend import Host, compile_gates, subsets
from five_certificate import A, B, E, F, triangles


def old_blocks(signal):
    blocks = A + [F[i] | {7} for i in (1, 2, 3)]
    if signal:
        blocks.append(frozenset([4, 5, 6, 8, 9, 10]))
    return blocks


class FiveHost(Host):
    """Each reader uses a direct signal pair. A separate block asks the root."""

    def __init__(self, free, lines, readers):
        n = len(free)
        self.probe = n+len(readers)
        self.arcs = lines+[(x, 0, n+i) for i, x in enumerate(readers)]
        self.arcs.append((self.probe, 0, 0))
        super().__init__(5, free+[set() for _ in range(len(readers)+1)], self.arcs)
        self.readers = readers
        self.edits = {}
        self.births = {}
        self.terminal = {}
        for j, x in enumerate([*readers, None]):
            sink = x is not None
            q = sorted(set().union(*self.main[n+j]))
            pts = self.fresh(11 if sink else 8)
            if sink:
                pts[0], pts[4] = q[0], q[2]
            else:
                pts[2], pts[3] = q[0], q[1]

            def image(s):
                return frozenset(pts[i] for i in s)

            self.edits[x] = image(E)
            self.births[x] = image(B)
            self.terminal[x] = [image(s) for s in old_blocks(sink)]
            self.main[n+j] = set().union(*(set(subsets(s, 5)) for s in self.terminal[x]))
            self.main[n+j].add(image(E))

    def records(self, on):
        return super().records(())-{e for x, e in self.edits.items() if x not in on}


def compile_keyed(system, goal, inputs, copies=0):
    from check_keyed import compile_system

    demands, links, controls, objects = compile_system(system, goal, inputs)
    echoes = list(range(len(demands), len(demands)+copies))
    demands.extend([1]*copies)
    links.extend((x, controls[0]) for x in echoes)
    free, lines, readers = compile_gates(demands, links, controls, direct=True)
    return FiveHost(free, lines, readers), objects, echoes


def decide(old_joint, edit, birth, old_simplices, permanent=()):
    """Return the new bit, global bit, and exact next table if at most two rise.

    'permanent' optionally holds the compressed, always-live clique contacts
    used by the tests. With explicit records leave this argument empty.
    """
    if birth is None:
        return False, False, old_joint
    main = set(subsets(birth, 5))
    assert edit in main and edit not in old_joint
    union = main | old_joint
    touch = any(len(s & birth) == 2 for s in old_simplices)
    if not touch:
        records = union | set(permanent)
        for e in main-old_joint:
            near = [x for x in records if x & e and x != e]
            if not any(triangles(e, f, g) for f, g in combinations(near, 2)):
                return False, False, old_joint
    count = len(main-old_joint)-1
    return True, count > 0, union if count <= 2 else None
