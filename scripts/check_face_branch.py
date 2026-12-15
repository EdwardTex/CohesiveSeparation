"""Realize the rank product, toggle individual p-tuples and peel all r-faces."""
from collections import Counter
from itertools import combinations, count, product
from math import prod

from check_caps import labels, triangle_motifs
from check_hub_truss import Host
from check_one_birth import edge


def subsets(w, size):
    return map(frozenset, combinations(w, size))


def padded(host, m, ids):
    # Supply m-2 extra triangles per logical edge. Each new side owns
    # a separate stable complete tripartite graph.
    graph = set(host.edges)
    blocks = set()
    for x, y in sorted(host.edges):
        for _ in range(m-2):
            z = next(ids)
            for v in (x, y):
                a = [v]+[next(ids) for _ in range(m-1)]
                b = [z]+[next(ids) for _ in range(m-1)]
                c = [next(ids) for _ in range(m)]
                for i, j, l in product(a, b, c):
                    graph.update([edge(i, j), edge(i, l), edge(j, l)])
                    blocks.add(frozenset((i, j, l)))
    triangles = {frozenset().union(*t) for t in triangle_motifs(graph)}
    return triangles, blocks


def peel(tops, r):
    motifs = [set(subsets(w, r)) for w in tops]
    support = Counter(x for motif in motifs for x in motif)
    return labels(support, motifs), max(support.values())


def check(p, r, m, slack):
    s = r+1+len(slack)
    k = m*prod(slack)
    assert p <= r or k == m
    host = Host([[[1]], [[0]]])
    original = set().union(*host.edges)
    ids = count(host.next_id)
    base, blocks = padded(host, m, ids)
    extras = [[next(ids) for _ in range(n)] for n in [m]*(r-2)+slack]
    combos = [frozenset(a) for a in product(*extras)]
    tops = {t | a for t in base for a in combos}
    switches = list(map(frozenset, host.switch))
    controls, backups = [], set()
    for e in switches:
        if p <= r:
            controls.append(e | frozenset(g[0] for g in extras[:p-2]))
        else:
            t = next(t for t in base if e <= t and t <= original)
            w = t | combos[0]
            key = t | frozenset(g[0] for g in extras[:p-3])
            controls.append(key)
            for g in extras[r-2:p-3]:
                backups.add((w-{g[0]}) | {next(ids)})
    tops.update(backups)
    # Encode the actual host by its p-shadow, including the private backups.
    records = {e for w in tops for e in subsets(w, p)}
    adj = {v: set() for w in tops for v in w}
    for e in records:
        for v in e:
            adj[v].update(e-{v})
    thick = [frozenset(a) for a in product(*extras[:r-2])]
    disabled = set(controls)
    records -= disabled
    probe = frozenset(host.probe[0]) | frozenset(g[0] for g in extras[:r-2])
    previous, old = {}, set()
    high = {x for w in blocks for a in combos for x in subsets(w | a, r)}
    for step in range(3):
        if step:
            key = controls[step-1]
            disabled.remove(key)
            records.add(key)
        current = {w for w in tops if all(e in records for e in subsets(w, p))}
        assert all(w in current for w in backups)
        table, d = peel(current, r)
        assert max(table.values()) <= k
        if r+1 == s:
            assert d <= k+1
        # Independently peel the projected base after excluding every triangle
        # that fails for some assignment of the thick parts.
        possible = {t for t in base if all(any(t | a in current for a in combos
                                              if h <= a) for h in thick)}
        base_labels, _ = peel(possible, 2)
        active = {t for t in possible if all(base_labels[e] >= m for e in subsets(t, 2))}
        expected = {x for t in active for a in combos for x in subsets(t | a, r)}
        assert {x for x, v in table.items() if v > (m-1)*prod(slack)} == expected
        assert all(v == k for x, v in table.items() if x in expected)
        assert all(v >= (m-1)*prod(slack) for w in current-backups for x in subsets(w, r))
        assert table[probe] == (k if step == 2 else (m-1)*prod(slack))
        if step < 2:
            assert high == expected
        if step:
            born = current-old
            assert len(born) == (k*m**(r-p) if p <= r else 1)
            # Exhaust every p-clique extension of the new tuple using the
            # common neighbors in its pair shadow, including partial faces.
            todo = [key]
            while todo:
                f = todo.pop()
                options = set.intersection(*(adj[v] for v in f))
                children = [f | {v} for v in options
                            if all(e in records for e in subsets(f | {v}, p))]
                assert children or f in born
                todo += children
            for w in born:
                for z in key:
                    assert any(w-{z} <= t for t in old)
            gains = {x for x in table if table[x] > previous.get(x, 0)
                     and not key <= x}
            assert bool(gains) == (step == 2)
        previous, old = table, current
    return len(tops)


if __name__ == '__main__':
    cases = witnesses = 0
    for r, m, slack in [(2, 2, []), (3, 2, []), (4, 2, []), (4, 2, [1, 1]),
                        (3, 2, [2, 1]), (3, 2, [2, 2]), (2, 3, []),
                        (3, 3, []), (2, 3, [2])]:
        for p in range(2, (r+1+len(slack) if prod(slack) == 1 else r)+1):
            witnesses += check(p, r, m, slack)
            cases += 1
    print('PASS.', cases, 'rank products,', 2*cases, 'insertions,', witnesses, 'top faces.')
