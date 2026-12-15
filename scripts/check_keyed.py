"""Compile keyed monotone support with shared input bits to one-birth edits.

An object has a list of (threshold, groups) demands. Each group represents
one distinct key. A rule in a group is a pair (required bits, dependencies).
"""
from itertools import permutations

from check_one_birth import Graph, layout, check_edit, simulate


def greatest(system, on):
    live = set(range(len(system)))
    while True:
        new = {x for x in live if all(
            sum(any(bits <= on and deps <= live for bits, deps in rules)
                for rules in groups) >= k for k, groups in system[x])}
        if new == live:
            return live
        live = new


def compile_system(system, goal, inputs):
    demands, links = [], []

    def gate(d, children=()):
        i = len(demands)
        demands.append(d)
        links.extend((i, x) for x in children)
        return i

    root = gate(2)
    bits = [gate(2, [root]) for _ in range(inputs)]
    objects = [gate(2, [root]) for _ in system]
    links.append((root, objects[goal]))
    bottom = gate(1)

    def both(nodes):
        if not nodes:
            return root
        acc = nodes[0]
        for x in nodes[1:]:
            acc = gate(2, [acc, x])
        return acc

    def threshold(k, groups):
        if k > len(groups):
            return bottom
        row = [root]+[bottom]*k
        for rules in groups:
            key = gate(1, [both([bits[i] for i in need]+[objects[j] for j in deps])
                           for need, deps in rules])
            row = [root]+[gate(1, [row[j], both([row[j-1], key])]) for j in range(1, k+1)]
        return row[k]

    for i, tests in enumerate(system):
        links.append((objects[i], both([threshold(k, g) for k, g in tests])))
    return demands, links, [root]+bits, objects


def check(system, goal, size):
    d, links, switches, objects = compile_system(system, goal, size)
    host = Graph(2, 4, 3, 1, d, links, switches)
    profiles = [(k, l, 1, 1) for k in range(1, 5) for l in range(1, 4)]
    cache = {}
    for order in permutations(range(size+1)):
        prev = None
        for j in range(size+2):
            prefix = frozenset(order[:j])
            if prefix not in cache:
                on = {i-1 for i in prefix if i}
                live = greatest(system, on)
                yes = 0 in prefix and goal in live
                gates = simulate(d, links, [switches[i] for i in prefix], j)
                assert (0 in gates) == yes
                assert {i for i, g in enumerate(objects) if g in gates} == (live if yes else set())
                if not yes:
                    assert not gates
                edges = host.edges | {host.keys[i] for i in prefix}
                all_faces, calc = layout(host, edges)
                table = {t: calc(t) for t in profiles}
                assert {i for i, g in enumerate(host.gates)
                        if host.spoke(g) in table[host.high]} == gates
                cache[prefix] = edges, all_faces, table, yes
            edges, faces, table, yes = cache[prefix]
            if prev is not None:
                before, old, past, was = prev
                check_edit(host, before, host.keys[order[j-1]])
                assert before | {host.keys[order[j-1]]} == edges
                for t in profiles:
                    assert past[t] <= table[t]
                    if not was:
                        assert bool((old & table[t])-past[t]) == (yes and t == host.high)
            prev = cache[prefix]
    return len(cache)


def main():
    # The two alternatives of the first key must never count twice.
    # Objects 0 and 1 form a genuinely cyclic support certificate.
    system = [
        [(2, [[({0}, set()), ({1}, set())], [(set(), {1})]]),
         (1, [[({2}, {2})]])],
        [(1, [[(set(), {0})]])],
        [],
        [(2, [[(set(), {2})]])],
    ]
    assert greatest(system, {0, 1}) == {2}
    assert greatest(system, {1, 2}) == {0, 1, 2}
    n = check(system, 0, 3)
    print('PASS.', n, 'states, all 24 switch orders, shared keys and cyclic dependencies.')


if __name__ == '__main__':
    main()
