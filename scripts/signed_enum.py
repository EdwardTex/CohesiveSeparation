"""Enumerate maximal signed cores/trusses via negative-motif masks.

Vertices are 0..n-1, edges are sorted pairs, neg is a subset of edges.
Maximality is by inclusion, the empty solution is permitted.
"""
from collections import defaultdict, deque
from itertools import product


def motifs(n, edges, neg, truss):
    if not truss:
        return set(range(n)), list(edges-neg), list(neg)
    neighbors = [set() for _ in range(n)]
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    pos, bad = [], []
    for u, v in edges:
        for w in neighbors[u] & neighbors[v]:
            if v < w:
                face = ((u, v), (u, w), (v, w))
                (bad if sum(e in neg for e in face) % 2 else pos).append(face)
    return edges, pos, bad


def maximal(n, edges, neg, truss, k, r):
    sites, pos, bad = motifs(n, edges, neg, truss)
    reverse = defaultdict(list)
    for face in pos:
        for x in face:
            reverse[x].append(face)

    def kernel(removals):
        live = set(sites)
        count = {x: len(reverse[x]) for x in live}
        stack = deque(x for x in live if count[x] < k)
        stack.extend(x for x in removals if x is not None)
        while stack:
            x = stack.pop()
            if x not in live:
                continue
            for face in reverse[x]:
                if all(y in live for y in face):
                    for y in face:
                        if y != x:
                            count[y] -= 1
                            if count[y] < k:
                                stack.append(y)
            live.remove(x)
        return frozenset(live)

    def allowed(S):
        counts = defaultdict(int)
        for face in bad:
            if all(x in S for x in face):
                for x in face:
                    counts[x] += 1
                    if counts[x] > r:
                        return False
        return True

    answers = set()
    for code in product(*(e if r == 0 else (*e, None) for e in bad)):
        S = kernel(code)
        if allowed(S) and not any(S <= T for T in answers):
            answers.difference_update({T for T in answers if T < S})
            answers.add(S)
    return answers
