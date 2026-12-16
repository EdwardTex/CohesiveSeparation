"""Incremental subtree occupancy. Query addresses depend only on the preloaded tree.

Precompute all update routes to make word reads and writes explicit. Static
tables serve as public functions in the cell-probe model. Balanced mode groups
a few binary levels into a word. Chain mode works on any rooted tree.
"""
from collections import Counter


def ancestors(parent, v):
    while v is not None:
        yield v
        v = parent[v]


class Occupancy:
    def __init__(self, parent, q, binary=False):
        n = len(parent)
        assert n and q >= 1 and parent[0] is None
        assert all(0 <= a < i for i, a in enumerate(parent) if i)
        self.parent, self.q, self.binary = tuple(parent), q, binary
        self.paths = paths = [tuple(reversed(list(ancestors(parent, v)))) for v in range(n)]
        self.above = list(map(frozenset, paths))
        if binary:
            assert max(Counter(parent).values()) <= 2
            self.width = max(1, n.bit_length().bit_length()-1)
            level = [(len(p)-1)//self.width for p in paths]
        else:
            size = [1]*n
            for v in reversed(range(1, n)):
                size[parent[v]] += size[v]
            level = [n.bit_length()-s.bit_length() for s in size]
        self.height = 1+max(level)
        self.k = 1
        while self.k**q < self.height:
            self.k += 1
        # A cell is named by a recursion depth and the top vertex of a component.
        self.reads = []
        self.plan = []
        self.bit = {}
        cells = Counter()
        for v, p in enumerate(paths):
            routes, probes = [], []
            for r in reversed(range(q)):
                groups = {}
                for u in p:
                    groups.setdefault(level[u]//(self.k**r), []).append(u)
                ids = {}
                for b, seq in groups.items():
                    head = seq[0]
                    addr = r, head
                    if not r and binary:
                        if v == seq[-1]:
                            self.bit[v] = 1 << cells[head]
                            cells[head] += 1
                            assert cells[head] <= n.bit_length()
                        payload = sum(self.bit[u] for u in seq)
                    else:
                        payload = seq[-1]
                    ids[b] = (addr, payload)
                probes.append(ids[level[v]//(self.k**r)][0])
                routes.append(ids)
            self.reads.append(tuple(probes))
            self.plan.append(routes)
        self.mem = {}

    def mark(self, v):
        parent_group = 0
        cost = 0
        for r, table in zip(reversed(range(self.q)), self.plan[v]):
            for b in reversed(range(self.k*parent_group, self.k*(parent_group+1))):
                if b not in table:
                    continue
                addr, payload = table[b]
                old = self.mem.get(addr)
                cost += 1
                if not r:
                    if self.binary:
                        self.mem[addr] = (old or 0) | payload
                    elif old is None or old in self.above[payload]:
                        self.mem[addr] = payload
                elif old is None:
                    self.mem[addr] = payload
                else:
                    parent_group = b
                    break
            else:
                break
        return cost

    def contains(self, v):
        # Read the full fixed list before decoding.
        row = [self.mem.get(addr) for addr in self.reads[v]]
        for (r, _), value in zip(self.reads[v], row):
            if value is None:
                continue
            if self.binary and not r:
                if value & self.bit[v]:
                    return True
            elif v in self.above[value]:
                return True
        return False


def address_rank(h, frequency, leaves, base):
    """Rank r is the first scale where an address is no longer light.
    The level-d sample has base**(2*d-1) elements. Light means probability
    below base**(-2*d). Rank d covers the entire intervening band.
    """
    assert frequency > 0
    for d in range(1, h+1):
        if frequency*base**(2*d) >= leaves:
            return d
    raise AssertionError("positive frequencies must reach a scale")


def staircase(rows, queries):
    """Check rank hits, and construct skew pairs by shifting the query index."""
    h = len(queries)
    assert all(set(r) and min(r) >= i for i, r in rows.items())
    assert all(max(q) <= i for i, q in enumerate(queries, 1))
    order = sorted(rows)
    for i in order:
        assert i <= h and all(rows[i] & queries[j-1] for j in range(i, h+1))
    pairs = [(rows[i], queries[i-2] if i > 1 else set()) for i in order]
    assert all(not (a & b) for a, b in pairs)
    assert all(a & b for j, (a, _) in enumerate(pairs) for _, b in pairs[j+1:])
    return pairs
