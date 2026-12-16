"""Incremental membership index under certified endpoint substitutions.

Vertices are integers in range(n). Each insertion supplies the endpoint x and
its partner y outside the edit. Other points may move under the certificate. Certification is a promise of the caller.
Only the old table is stored. Dictionaries implement sparse direct addresses.
"""
from collections import Counter
from itertools import combinations


class TagIndex:
    def __init__(self, n, p, r, live, *, counters_only=False):
        assert 1 <= p <= n and 1 <= r <= n
        self.n, self.p, self.r = n, p, r
        self.live = set()
        assert not counters_only or r == p
        self.counters_only = counters_only
        self.count = Counter()
        self.tree = Counter()
        self.root = 1 << ((n ** (r - 1) - 1).bit_length())
        for obj in live:
            self._add(frozenset(obj))

    def _add(self, obj):
        assert len(obj) == self.r and obj not in self.live
        self.live.add(obj)
        if self.p > 1:
            for key in combinations(obj, self.p):
                self.count[frozenset(key)] += 1
        for x in obj:
            self.count[frozenset([x])] += 1
            if self.counters_only:
                continue
            code = 0
            for v in sorted(obj - {x}):
                code = code * self.n + v
            node = self.root + code
            while node:
                self.tree[x, node] += 1
                node //= 2

    def _difference(self, x, y):
        stack = [1]
        while stack:
            j = stack.pop()
            a, b = self.tree[x, j], self.tree[y, j]
            assert a <= b
            if a == b:
                continue
            if j < self.root:
                stack.extend((2*j, 2*j+1))
            else:
                code = j - self.root
                points = [x]
                for _ in range(self.r - 1):
                    code, v = divmod(code, self.n)
                    points.append(v)
                yield frozenset(points)

    def predict(self, edit, x, y):
        """Return (old promotions, newly feasible live objects) before writing."""
        edit = frozenset(edit)
        assert len(edit) == self.p and x in edit and y not in edit
        total = self.count[frozenset([y])] - self.count[frozenset([x])]
        new = self.count[(edit - {x}) | {y}]
        assert 0 <= new <= total
        return total - new, new

    def insert(self, edit, x, y):
        edit = frozenset(edit)
        old, new = self.predict(edit, x, y)
        # Read the entire difference before updating any subtree counts.
        if not self.counters_only:
            born = set(self._difference(x, y))
        elif not old:
            # A frozen step at r=p can add at most the edited record.
            born = {edit} if new else set()
        else:
            born = {(obj - {y}) | {x} for obj in self.live if y in obj} - self.live
        promoted = {a for a in born if not edit <= a}
        assert (len(promoted), len(born - promoted)) == (old, new)
        for obj in born:
            self._add(obj)
        return promoted, born - promoted
