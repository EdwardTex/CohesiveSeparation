"""Share one or two physical switches between Core and the selector."""
from itertools import product

from bipartite_gates import contact_network
from causes import cone_input, edge
from star_pair import StarPair


def cofactors(asks, m):
    """Compile four restrictions, with heavy input gates 1 through m-2."""
    assert len(asks) > m and not any(asks[1:m+1])
    net = [[] for _ in range(m-1)]
    out = []
    for a, b in product((False, True), repeat=2):
        # Keep just one switch per remaining input across all four copies.
        loc = {i: i-2 for i in range(3, m+1)}
        for i in range(len(asks)):
            if i not in loc:
                loc[i] = len(net)
                net.append([])
        for i, gate in enumerate(asks):
            net[loc[i]] = [[loc[j] for j in clause] for clause in gate]
        net[loc[1]] = [] if a else [[]]
        net[loc[2]] = [] if b else [[]]
        out.append(loc[0])
    f00, f01, f10, f11 = out
    either = len(net)
    net.append([[f10, f01]])
    net[0] = [[f11]]
    return net, [[0, either, f00], [0, f01], [0, f10]]


class HighCore(StarPair):
    """The first 'share' inputs own just one edge. The rest own two."""

    def __init__(self, m, core, truss, variables, clauses, share):
        assert 1 <= share <= min(m, 2)
        self.share = share
        super().__init__(m, core, truss, variables, clauses)
        self.level = k = 2*self.d+2
        # No triangle is introduced. A class is independent even at all-on.
        for group in self.colors:
            left, right = self.points(k), self.points(k)
            self.parts(left, right)
            self.parts(group, right[:k-3])
        assert len(set(self.keys+self.core_keys)) == 2*m-share

    def core_network(self, core):
        if self.share == 1:
            net = [row+[[0]] for row in core]
            cells, ports, probe = cone_input(net, range(1, self.m+1))
            loc = {-1: self.x, ports[0]: self.y[0]}
            keys = [(-1, v) for v in ports]
        else:
            net, contacts = cofactors(core, self.m)
            cells, keys, probes, _, external = contact_network(
                [row+[[0]] for row in net], range(1, self.m-1), 3, 3, contacts)
            cells -= set(keys)
            probe = probes[0]
            loc = dict(zip(external, [self.x, *self.y[:2]]))

        rows, cols = map(set, zip(*cells))
        for u in sorted((rows | cols)-loc.keys()):
            loc[u] = self.fresh()
        self.core_port = loc[probe]
        self.core_keys = [edge(loc[u], loc[v]) for u, v in keys]
        self.base.update(edge(loc[u], loc[v]) for u, v in cells)
        # In the two-switch case all three external rows are pairwise
        # adjacent at all-on, via the selector installed by StarPair.
        special = set(self.y[:2]) if self.share == 2 else set()
        self.colors = [{loc[u] for u in part}-special for part in (rows, cols)]
        self.colors.extend([{v} for v in sorted(special)])
        if self.share == 1:
            assert self.core_keys[0] == self.keys[0]
        else:
            self.core_keys = self.keys[:2]+self.core_keys

    def snapshot(self, a, b=None):
        if b is not None:
            assert (a ^ b) & ((1 << self.share)-1) == 0
        return super().snapshot(a, b)
