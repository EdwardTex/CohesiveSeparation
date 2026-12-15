"""Independent maximal-solution oracle for the signed branch constructions."""
from collections import defaultdict, deque

from check_signed import Host, pair


def maximum_family(host, on, repair=False):
    """Peel positive deficits and branch on violated upper constraints."""
    truss, k, r = host.truss, host.k, host.r
    def edge(e):
        return pair(*map(host.find, e))
    edges = set(map(edge, host.edges))
    neg = set(map(edge, host.neg))
    a, b = edge(host.switch)
    if repair:
        for x, index in [(a, 3), (b, 4)]:
            anchor = host.seams[index, 0][0]
            edges.add(pair(x, anchor))
    if not on:
        edges.remove((a, b))
    pos, rev = defaultdict(list), defaultdict(list)
    bad = defaultdict(list)
    adj = defaultdict(set)
    for x, y in edges:
        adj[x].add(y)
        adj[y].add(x)

    def record(face, negative):
        for x in face:
            (bad if negative else pos)[x].append(face)
            if not negative:
                rev[x].append(face)

    if truss:
        P = edges
        for x, y in edges:
            for z in adj[x] & adj[y]:
                if y < z:
                    f = frozenset(((x, y), (x, z), (y, z)))
                    record(f, len(neg & f) % 2)
    else:
        P = set(adj)
        assert all(not (adj[x] & adj[y]) for x, y in edges)
        for e in edges:
            record(frozenset(e), e in neg)
    assert all(len(pos[x]) >= k for x in P)
    high = {x for x in P if len(pos[x]) > k}
    assert all(sum(f <= high for f in pos[x]) <= k for x in high)
    answers = set()
    visited = set()

    def search(T, count, stack):
        while stack:
            x = stack.popleft()
            if x not in T:
                continue
            for f in rev[x]:
                if f <= T:
                    for y in f-{x}:
                        count[y] -= 1
                        if count[y] < k:
                            stack.append(y)
            T.remove(x)
        key = frozenset(T)
        if key in visited or any(key <= ans for ans in answers):
            return
        visited.add(key)
        for x in bad:
            if x in T:
                hits = [f for f in bad[x] if f <= T]
                if len(hits) > r:
                    for y in frozenset.union(*hits[:r+1]):
                        search(T.copy(), count.copy(), deque([y]))
                    return
        answers.difference_update({ans for ans in answers if ans < key})
        answers.add(key)

    search(P.copy(), {x: len(pos[x]) for x in P}, deque())
    return answers


def run():
    total = 0
    for truss, k, r in [(False, 2, 0), (False, 3, 1), (True, 2, 0), (True, 3, 1)]:
        for mask in range(4):
            # Two free outer assignments. The optional ring can choose
            # a witness only for bits enabled in mask. Key excludes the ring.
            bans = [(0, 1), (2, 3), (0, 5), (1, 4)]
            bans += [(3, i+4) for i in range(2) if not mask & (1 << i)]
            host = Host(truss, k, r, [[[0]], [[1]], [[2]], [[3], [4, 5], [6]]], bans, 2)
            s, t = (maximum_family(host, on) for on in (False, True))
            assert (len(s), len(t-s), len(s-t)) == (2, 2, 2-mask.bit_count())
            total += 1
            if truss:
                continue
            rings = [[[0]], [[1]], [[2]], [[3], [4, 5], [6]], [[7], [8, 9], [10]]]
            bans = [(0, 1), (4, 9), (5, 8)]
            for a in (4, 8):
                bans.extend([(0, a+1), (1, a)])
                bans += [(a-1, a+i) for i in range(2) if not mask & (1 << i)]
            host = Host(False, k, r, rings, bans, 2)
            s, t = (maximum_family(host, on, repair=True) for on in (False, True))
            assert (len(s), len(t), len(t-s), len(s-t)) == (
                2, 2, 2-mask.bit_count(), 2-mask.bit_count())
            total += 1
    print(f"PASS. {total} signed edits compared by exhaustive branching on physical conflicts.")


if __name__ == '__main__':
    run()
