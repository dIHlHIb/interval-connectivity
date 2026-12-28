"""Degree-independent algorithm with a packed unary histogram."""
from collections import deque


def insert(table, value):
    # Each bucket is a run of one bits followed by a zero delimiter, LSB first.
    pos = 0
    for _ in range(value):
        while (table >> pos) & 1:
            pos += 1
        pos += 1
    low = table & ((1 << pos) - 1)
    return low | (1 << pos) | ((table >> pos) << (pos + 1))


def select(table, rank):
    value = 0
    while table:
        if table & 1:
            if rank == 0:
                return value
            rank -= 1
        else:
            value += 1
        table >>= 1
    raise ValueError("invalid rank")


def diameter(rows, n, p):
    windows = max(1, min(n, p // 2))
    width = (n + windows - 1) // windows
    here = count = passes = 0
    for lo in range(0, n, width):
        hi = min(lo + width, n)
        table = 0
        passes += 1
        for i, nb in rows:
            if lo <= i < hi:
                table = insert(table, min(max(i, max(nb, default=i)), hi) - lo)
        if table.bit_length() > 2 * (hi - lo):
            raise ValueError("histogram overflow")
        while lo <= here < hi and here != n - 1:
            nxt = lo + select(table, here - lo)
            if nxt == hi:  # recover the exact target from this one row
                passes += 1
                for i, nb in rows:
                    if i == here:
                        nxt = max(nb)
            if nxt <= here:
                raise ValueError("failed to move right")
            here = nxt
            count += 1
    if here != n - 1 or passes > p:
        raise ValueError("pass budget or endpoint")
    return count


def possibilities(n, prefix=()):
    i = len(prefix)
    if i == n - 1:
        yield prefix + (n - 1,)
        return
    for j in range(max(i + 1, prefix[-1] if prefix else 0), n):
        yield from possibilities(n, prefix + (j,))


def eccentricity(rows, src):
    dist = {src: 0}
    queue = deque([src])
    while queue:
        u = queue.popleft()
        for v in rows[u][1]:
            if v not in dist:
                dist[v] = dist[u] + 1
                queue.append(v)
    return max(dist.values())


def main():
    count = runs = 0
    for n in range(1, 10):
        for R in possibilities(n):
            rows = [(i, [j for j in range(n) if i != j and max(i, j) <= R[min(i, j)]])
                    for i in range(n)]
            want = max(eccentricity(rows, i) for i in range(n))
            for perm in (rows[::-1], rows[1::2] + rows[::2]):
                for p in range(1, 2 * n + 2):
                    if diameter(perm, n, p) != want:
                        raise ValueError((R, p, want))
                    runs += 1
            count += 1
    if count != 2056:
        raise ValueError(count)
    print("Degree-independent windows passed on", count, "orders and", runs, "runs")


if __name__ == "__main__":
    main()
