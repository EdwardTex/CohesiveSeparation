"""Boundary pairs, maximal middle assignments and local output classes."""
from collections import defaultdict
from itertools import combinations
from random import Random

from check_caps import labels
from check_time_events import edge_core


def leaf(stream, i, d, k, kind, start, end):
    # The incoming state represents [i-d,i+d); outgoing shifts one bit.
    avail = [j for j in range(i-d, i+d+1) if start <= j < end]
    x, y = stream[i]
    rules = []
    if kind == 'truss':
        for j, l in combinations(avail, 2):
            if i in (j, l) or max(i, l)-min(i, j) > d:
                continue
            es = {stream[i], stream[j], stream[l]}
            if len(es) == 3 and len(set().union(*es)) == 3:
                rules.append({j, l})
    t = {}
    for mask in range(1 << len(avail)):
        s = {j for b, j in enumerate(avail) if mask >> b & 1}
        if i in s:
            if kind == 'core':
                if not all(sum(v in stream[j] for j in s) >= k for v in (x, y)):
                    continue
            elif sum(r <= s for r in rules) < k:
                continue
        bits = sum(1 << (j-i+d) for j in s)
        t[bits % (1 << (2*d)), bits >> 1] = int(i in s)
    return t


def choices(left, right):
    by_first = defaultdict(list)
    for m, b in right:
        by_first[m].append(b)
    centers = defaultdict(int)
    for a, m in left:
        for b in by_first[m]:
            centers[a, b] |= m
    return centers


def join(left, right, compact=True):
    classes, result = {}, {}
    for (a, b), m in choices(left, right).items():
        v = (left[a, m], right[m, b])
        result[a, b] = classes.setdefault(v, len(classes)) if compact else v
    return result


def view(middle, stream, start, width, d, k, kind, lo, hi):
    def check(i):
        return leaf(stream, i, d, k, kind, start, start+width)

    # Keep boundary bits explicit. Interior labels are represented by one
    # class identifier, shared by the two windows only within this call.
    data = {key: ({}, val) for key, val in middle.items()}
    for i in reversed(range(start, lo)):
        data = {key: ({**prev, i: bit}, val) for key, (bit, (prev, val))
                in join(check(i), data, False).items()}
    for i in range(hi, start+width):
        data = {key: ({**prev, i: bit}, val) for key, ((prev, val), bit)
                in join(data, check(i), False).items()}
    a = b = 0
    for s, t in data:
        a |= s
        b |= t
    return data[a, b]


def queue(tokens, length):
    # A block's suffixes are computed one per tick during the next block.
    size = max(1, length//2)
    suffix, whole = {}, {}
    for t, item in enumerate(tokens):
        block, offset = divmod(t, size)
        current = join(current, item) if offset else item
        if offset == size-1:
            whole[block] = current
        if block:
            j = block*size-1-offset
            suffix[j] = join(tokens[j], suffix[j+1]) if offset else tokens[j]
        if t+1 < length:
            continue
        start = t+1-length
        first = start//size
        if first == block:
            yield current
            continue
        result = whole[first] if start % size == 0 else suffix[start]
        for b in range(first+1, block):
            result = join(result, whole[b])
        yield join(result, current)


def direct(stream, start, width, d, k, kind):
    data = {i: stream[i] for i in range(start, start+width)}
    if kind == 'truss':
        triangles = [set(f) for f in combinations(data, 3) if max(f)-min(f) <= d
                     and len({data[i] for i in f}) == 3
                     and len(set().union(*(data[i] for i in f))) == 3]
        return {x for x, v in labels(data, triangles).items() if v >= k}
    # Repeated pairs are distinct events in these streams.
    if len(set(data.values())) == width:
        ans = edge_core({e: i for i, e in data.items()}, d, k)
        return {i for i, e in data.items() if e in ans}
    s = set(data)
    while True:
        new = {i for i in s if all(sum(v in data[j] and abs(i-j) <= d for j in s) >= k
                                   for v in data[i])}
        if s == new:
            return s
        s = new


def check():
    rng = Random(12)
    edges = list(combinations(range(4), 2))
    hits = defaultdict(int)
    for kind in ('core', 'truss'):
        for d in (1, 2, 3):
            for k in (1, 2, 3):
                stream = rng.choices(edges, k=48)
                tokens = [leaf(stream, i, d, k, kind, 0, len(stream))
                          for i in range(d+1, len(stream)-d-1)]
                for width in (2*d+2, 2*d+5, 2*d+10, 2*d+13):
                    q = queue(tokens, width-2*d-1)
                    for start in range(len(stream)-width):
                        interior = next(q)
                        lo, hi = start+d+1, start+width-d
                        args = width, d, k, kind
                        a, b = [direct(stream, t, *args) for t in (start, start+1)]
                        (x, u), (y, v) = [view(interior, stream, t, *args, lo, hi)
                                          for t in (start, start+1)]
                        assert all(bool(x[j]) == (j in a) for j in x)
                        assert all(bool(y[j]) == (j in b) for j in y)
                        assert (u == v) == not_changed(a, b, range(lo, hi))
                        changed = u != v or any(x[j] != y[j] for j in x.keys() & y.keys())
                        assert changed != not_changed(a, b, range(start+1, start+width))
                        hits[kind, changed] += 1
    assert len(hits) == 4
    return dict(hits)


def not_changed(a, b, positions):
    return not (a ^ b).intersection(positions)


if __name__ == '__main__':
    print('PASS. Adjacent window flags:', check())
