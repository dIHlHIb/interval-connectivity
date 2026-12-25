"""Independent finite tests for the adjacency-list lower bounds. Python 3.8+."""
from itertools import product
from collections import Counter

# Each block of five labels is owned by one player. Order: L, R, A, B, V_next.
def batch(i, visible, pad):
    m = len(visible)
    for col, (x, y) in enumerate(visible):
        start = 15 * col
        base = start + 5 * i
        before = start + 5 * ((i - 1) % 3)
        after = start + 5 * ((i + 1) % 3)
        lo, hi, a, b, v = range(base, base + 5)
        left, right = (a, b) if y else (b, a)
        yield lo, [left] + ([base-4] if base else [])
        yield hi, [right] + ([base+5] if base+5 < 15*m+pad else [])
        yield a, [lo if y else hi, b if x else before+4]
        yield b, [hi if y else lo, a if x else v]
        yield v, [before+4 if x else b, after+4 if y else after+2]
    if i == 2:
        for w in range(15*m, 15*m + pad):
            yield w, [w-1 if w > 15*m else w-4] + ([w+1] if w+1 < 15*m+pad else [])


def verify(cols, pad):
    n = 15 * len(cols) + pad
    rows = {}
    for i in range(3):
        public = [(c[i], c[(i+1) % 3]) for c in cols]
        for u, nbr in batch(i, public, pad):
            assert u not in rows and u not in nbr and len(nbr) == len(set(nbr))
            rows[u] = set(nbr)
    assert set(rows) == set(range(n))
    last = n-1 if pad else n-4
    for u, nbr in rows.items():
        assert len(nbr) == 2 - (u in (0, last))
        assert all(u in rows[w] for w in nbr)

    # Reconstruct a unit interval model from source 0 via successive distance
    # layers. Verify the entire adjacency relation, including every nonedge.
    dist = {0: 0}
    queue = [0]
    for u in queue:
        for w in rows[u]:
            if w not in dist:
                dist[w] = dist[u]+1
                queue.append(w)
    triangles = [{15*j+i for i in (4, 9, 14)}
                 for j, c in enumerate(cols) if sum(c) == 3]
    assert set(dist).isdisjoint(set().union(*triangles))
    assert len(dist) == n - 3*len(triangles)
    assert dist[last] == len(dist)-1
    start = {u: 3*d for u, d in dist.items()}
    for j, tri in enumerate(triangles):
        for r, w in enumerate(sorted(tri)):
            start[w] = 3*n + 9*j + r
    # Closed intervals of length four. Sorted starts allow a short sweep.
    actual = {u: set() for u in rows}
    order = sorted(start, key=start.get)
    for j, u in enumerate(order):
        k = j+1
        while k < n and start[order[k]] <= start[u]+4:
            v = order[k]
            actual[u].add(v)
            actual[v].add(u)
            k += 1
    assert actual == rows
    return len(triangles)


def main():
    if not __debug__:
        raise SystemExit("Run without -O")
    states = list(product(range(2), repeat=3))
    hist = Counter()
    for m in range(1, 5):
        for cols in product(states, repeat=m):
            # All remainders through two columns. Then stress longer chains.
            for pad in (range(15) if m <= 2 else (0, 1, 14)):
                hist[verify(cols, pad)] += 1
    print("Cases by number of triangles:", sorted(hist.items()))
    print("Verified streams:", sum(hist.values()))


if __name__ == "__main__":
    main()
