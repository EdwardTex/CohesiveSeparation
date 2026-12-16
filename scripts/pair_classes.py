"""Classify selective triangle support and evaluate the one-peer global test.

The implementation materializes sets. The space bounds in the paper proof
use implicit graphs and repeated connectivity calls.
"""
from collections import defaultdict
from itertools import combinations, product


def classify(table):
    """Rows use (a,b,c) in any edge order. Use rooted.expand to close under permutations."""
    active = {t for row in table for t in row}
    while True:
        rows = {c: a for c, a in table.items() if a and set(c) <= active}
        keep = {c[i] for c, a in rows.items() for i in a}
        if keep == active:
            break
        active = keep
    reach = {t: {t} for t in active}
    strict = set()
    views = {t: set() for t in active}
    for (a, b, c), ends in rows.items():
        if 0 in ends:
            reach[a].add(b)
            if 1 in ends:
                views[a].add((b, c))
            else:
                strict.add((a, b))
    for a in active:
        for b in active:
            if a in reach[b]:
                reach[b].update(reach[a])
    feedback = any(a in reach[b] for a, b in strict)
    forks = []
    for p in sorted(active):
        for a, b in combinations(sorted({v for v, _ in views[p]}), 2):
            diff = [views[a] - views[b], views[b] - views[a]]
            if all(diff):
                fans = [min(z for v, z in views[p] if v == u) for u in (a, b)]
                forks.append((p, (a, b), fans, [min(d) for d in diff]))
    return active, bool(strict), feedback, views, forks


def one_peer(table, *, repeat=True, dedup=True):
    active, _, feedback, _, forks = classify(table)
    if not active:
        return "empty"
    if feedback:
        return "P"
    return "NL" if repeat and dedup and forks else "L"


def predictions(table, peers, *, repeat=True, dedup=True):
    """Order: given global, given designated, raw global, raw designated."""
    active, strict, _, _, _ = classify(table)
    if not active:
        return ("empty",)*4
    q = one_peer(table, repeat=repeat, dedup=dedup)
    if not peers:
        return ("P",)*4
    if peers == 1:
        return q, "P", "P", "P"
    raw = "P" if strict else q
    return "AC0", "AC0", raw, raw


def core(adj, fixed):
    """Two different endpoint keys, including the fixed ones."""
    live = set(adj)
    while True:
        nxt = {v for v in live if len(fixed[v] | {w[0] for w in adj[v] & live}) >= 2}
        if live == nxt:
            return live
        live = nxt


def compressed(adj, fixed):
    """Compress even-distance classes by actual neighbourhood inclusion."""
    same = {v: {v} for v in adj}
    for neighbors in adj.values():
        for u in neighbors:
            same[u].update(w for w in neighbors if w[0] == u[0])
    rep = {}
    for v in adj:
        if v in rep:
            continue
        group = {v}
        stack = [v]
        while stack:
            u = stack.pop()
            stack.extend(same[u]-group)
            group.update(same[u])
        r = max(group, key=lambda u: len(adj[u]))
        assert all(adj[u] <= adj[r] for u in group)
        rep.update(dict.fromkeys(group, r))
    graph = {v: {rep[w] for w in adj[v]} for v in set(rep.values())}
    assert all(len({w[0] for w in ns}) == len(ns) for ns in graph.values())

    def escape(prev, v):
        if fixed[v]-{prev}:
            return True
        return any(w[0] != prev and fixed[w]-{v[0]} for w in adj[v])

    def branch(prev, v):
        if escape(prev[0], v):
            return True
        # Start taking edges between representatives after this original step.
        for w in adj[v]:
            if w[0] == prev[0]:
                continue
            first, banned = rep[w], rep[v]
            seen = {first}
            stack = [(first, banned)]
            while stack:
                b, a = stack.pop()
                if escape(a[0], b):
                    return True
                for c in graph[b]-{a}:
                    if c == banned or c in seen:
                        return True
                    seen.add(c)
                    stack.append((c, b))
        return False

    return {v for v in adj if len(fixed[v] | {w[0] for w in adj[v] if branch(v, w)}) >= 2}


def project(before, edit, old, table, x=0, peer=1, dedup=True):
    """Given the exact old bits, decide a global rise in a stratified table."""
    active, _, feedback, _, forks = classify(table)
    if feedback:
        raise ValueError("the strict-feedback case requires the general solver")
    _, v, a = edit
    assert edit[0] == x and x < peer < v
    known = set(old)
    if (peer, v, a) in old:
        known.add(edit)
    spokes, bases = defaultdict(list), defaultdict(list)
    for e in before | {edit}:
        i, j, t = e
        if t in active:
            if i == x:
                spokes[j].append(e)
            elif i != peer:
                bases[i, j].append(e)
    adj = {e[1:]: set() for entries in spokes.values() for e in entries}
    fixed = {v: set() for v in adj}
    rows = []
    for (i, j), choices in bases.items():
        for f in product(spokes.get(i, []), spokes.get(j, []), choices):
            takes = table.get(tuple(e[2] for e in f), ())
            if not takes or any(e not in known for l, e in enumerate(f) if l not in takes):
                continue
            rows.append((f, takes))
            for l in (0, 1):
                if l not in takes:
                    continue
                u, w = f[l][1:], f[1-l][1:]
                if 1-l in takes:
                    adj[u].add(w)
                else:
                    fixed[u].add(w[0])
    if dedup:
        live = core(adj, fixed)
        if not forks:
            assert live == compressed(adj, fixed)
    else:
        # Each triangle contributes separately, even with the same endpoint.
        live = set(adj)
        while True:
            counts = defaultdict(int)
            for f, takes in rows:
                touched = {f[i][1:] for i in takes if i != 2}
                if touched <= live:
                    for v in touched:
                        counts[v] += 1
            nxt = {v for v in live if counts[v] >= 2}
            if nxt == live:
                break
            live = nxt
    return any(edit in f and all(f[i][1:] in live for i in takes if i != 2)
               and any(f[i] != edit and f[i] not in old for i in takes)
               for f, takes in rows)


def frozen_class(table, alphabet):
    """One peer, old bits, endpoint keys, inserting a second type on an existing pair."""
    if len(alphabet) < 2:
        return "no edits"
    if all(len(table.get(row, ())) == 3 for row in product(alphabet, repeat=3)):
        return "always no"
    q = one_peer(table)
    return "always no" if q == "empty" else q
