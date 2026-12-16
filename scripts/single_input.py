"""One star edge per logical input, shared by both full tables and existence."""
from causes import edge
from star_pair import StarPair, PairQuery


class SharedRing(StarPair):
    def core_network(self, core):
        q, w, _, cells = self.ring(core)
        rename = dict(zip(w, self.y))
        self.core_port = q
        self.rows = {a for a, _ in cells}
        self.cols = {rename.get(b, b) for _, b in cells}
        self.early = {edge(a, rename.get(b, b)) for a, b in cells}
        self.base.update(self.early)
        self.core_keys = self.keys

    def snapshot(self, mask):
        return self.base | {e for i, e in enumerate(self.keys) if mask >> i & 1}


class Signed(SharedRing):
    def __init__(self, *args):
        super().__init__(*args)
        # Every exterior vertex is on the column side except the center.
        self.zero = self.rows.copy()
        for v in sorted(self.rows | self.cols):
            left, right = self.points(6), self.points(6)
            self.zero.update(left[:3]+right[:3])
            self.parts(left, right)
            for u in (left[:3] if v in self.zero else left[3:]):
                self.link(v, u)


class TwoDates(SharedRing):
    def __init__(self, *args):
        super().__init__(*args)
        # At positive radii all ring vertices have level 2D. These
        # one-vertex attachments are invisible to the date-zero ring.
        size = 2*self.d
        for v in sorted(self.rows | self.cols):
            self.parts([v]+self.points(size-1), self.points(size))

    def stamp(self, mask):
        return {e: int(e not in self.early and e not in self.keys) for e in self.snapshot(mask)}


class SignedPairs(Signed, PairQuery):
    """Fixed target five. The star is shared, the leaf relation is bipartite."""


class TwoDatePairs(TwoDates, PairQuery):
    """As above with the selector in the two-date union."""
