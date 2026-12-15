"""Geometric amortization for polynomially dense prefix enumerators."""


def schedule(ticks, n, p):
    """Geometric amortization on deterministic candidate ticks.

    Each prefix of t ticks has produced at least t/p distinct outputs.
    The whole sequence takes at most p * 2**n ticks.
    """
    streams = [iter(ticks()) for _ in range(n+1)]
    start = [0] + [p << i for i in range(n)]
    stop = [p << i for i in range(n+1)]
    at = [0]*(n+1)
    limit = stop[-1]
    while True:
        for i in reversed(range(n+1)):
            end = min(limit, stop[i], at[i] + 2*p)
            produced = False
            while at[i] < end:
                try:
                    value = next(streams[i])
                except StopIteration:
                    limit = at[i]
                    break
                at[i] += 1
                if at[i] > start[i] and value is not None:
                    produced = True
                    yield value
                    break
            if produced:
                break
        else:
            assert all(x >= min(limit, b) for x, b in zip(at, stop))
            return
