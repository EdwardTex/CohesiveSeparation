"""Unit-threshold examples and circuit inputs from docs/RANK-SWITCH.md."""
from blend import Host, subsets


def promotion(p):
    """Two permanent pair payments. Compress the dense blocks as in blend."""
    assert p >= 5
    edit = frozenset(range(p))
    birth = edit | {p}
    old = set()
    for i in edit:
        leaf = p+1+(int(i == 0) if p == 5 else i)
        old.update(subsets(birth-{i} | {leaf}, p))
    weight = {frozenset([i, 3*p+i//2]): 1 for i in range(4)}
    return edit, birth, old, weight


class SwitchHost(Host):
    """A designated sink gate reads the edit via two private receiving ports."""

    def __init__(self, p, free, lines, sinks, guarded=None):
        assert p >= 6
        super().__init__(p, free, lines)
        if guarded is None:
            guarded = p >= 7
        self.sites = {}
        self.extra = set()
        for y in sinks:
            assert not free[y] and all(x != y for x, _, _ in lines)
            # Host numbers each gate consecutively. Its returns use offsets 0,2.
            q = sorted(set().union(*self.main[y]))
            a, c, t = q[1], q[3], q[4]
            z, xa, xc = self.fresh(3)
            U = frozenset(self.fresh(p-2))
            H = frozenset([a, c, t])
            edit = U | {a, c}
            B = edit | {z}
            X = B | {t}
            zones = []
            parts = [B-{a} | {xa}, B-{c} | {xc}]
            local = set()
            for s in parts:
                local.update(subsets(s, p))
            for u in U:
                zone = X-{u}
                if guarded:
                    zone |= set(self.fresh(1))
                zones.append(zone)
                local.update(e for e in subsets(zone, p) if len(e & H) >= 2)
            self.sites[y] = edit, B, H, U, X, zones, parts, local
            self.extra.update(local)

    def records(self, on):
        return super().records(()) | self.extra | {self.sites[y][0] for y in on}
