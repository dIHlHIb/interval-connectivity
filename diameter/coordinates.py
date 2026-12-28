"""Exhaustive independent diameter test using interval endpoints and bitsets."""
from itertools import accumulate, product


def test(m, x, y, r):
    gaps = []
    for j in range(m):
        a = (x >> j) & 1
        b = (y >> j) & 1
        gaps.extend([11 + 5*a, 8, 11 + 5*b, 18,
                     16 - 5*a, 8, 11, 18,
                     11, 8, 16 - 5*b, 18])
    gaps.extend([18] * r)
    left = list(accumulate([0] + gaps[:-1]))
    n = 12*m + r
    # Closed neighborhoods. At round t, reach[i] contains the vertices
    # reachable from i with at most t edges, including i itself.
    rows = [[k for k in range(n) if abs(left[k] - z) <= 20] for z in left]
    reach = [1 << i for i in range(n)]
    full = (1 << n) - 1
    for d in range(n):
        if all(bits == full for bits in reach):
            want = 9*m - 1 + r + bin(x & y).count("1")
            if d != want or d and previous[0] & (1 << (n-1)):
                raise ValueError((m, x, y, r, d, want))
            return
        previous = reach
        reach = [0] * n
        for i, row in enumerate(rows):
            for k in row:
                reach[i] |= previous[k]
    raise ValueError(("disconnected", m, x, y, r))


if __name__ == "__main__":
    count = 0
    for m in range(1, 4):
        for x, y in product(range(2**m), repeat=2):
            for r in range(12):
                test(m, x, y, r)
                count += 1
    if count != 1008:
        raise ValueError(count)
    print("Independent coordinate-only all-pairs check passed on", count, "graphs")
