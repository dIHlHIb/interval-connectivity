"""Finite checks for the diameter note. Standard library only.

    python3 -B check.py

Vertices are 0..n-1 in path order. In gadget g the four roles are
4g = a, 4g+1 = y', 4g+2 = x', 4g+3 = b. Alice owns a and x', Bob owns y' and b.
Errors are raised explicitly, so running with -O does not disable them.
"""
from collections import deque
from itertools import product


class Bad(Exception):
    pass


def need(ok, why):
    if not ok:
        raise Bad(why)


# Lists as the two players print them. Neither function sees the other's string.

def alice_lists(x):
    out = {}
    for i, bit in enumerate(x):
        for g, u in zip(range(3 * i, 3 * i + 3), (bit, 1 - bit, 0)):
            a, yy, xx, b = range(4 * g, 4 * g + 4)
            out[a] = [yy] if a == 0 else [a - 1, yy]
            out[xx] = [yy, b]
            if u == 0:
                out[a].append(xx)
                out[xx].insert(0, a)
    return out


def bob_lists(y, r):
    out, core = {}, 12 * len(y)
    last = core + r - 1
    for i, bit in enumerate(y):
        for g, v in zip(range(3 * i, 3 * i + 3), (bit, 0, 1 - bit)):
            a, yy, xx, b = range(4 * g, 4 * g + 4)
            out[yy] = [a, xx]
            out[b] = [xx] if b == last else [xx, b + 1]
            if v == 0:
                out[yy].append(b)
                out[b].insert(0, yy)
    for w in range(core, core + r):  # public padding path
        out[w] = [w - 1] if w == last else [w - 1, w + 1]
    return out


# The same graph from closed intervals of length 20, by testing every pair.

def coordinate_graph(x, y, r):
    left, at = [], 0
    for s, t in zip(x, y):
        for u, v in ((s, t), (1 - s, 0), (0, 1 - t)):
            for gap in (16 if u else 11, 8, 16 if v else 11, 18):
                left.append(at)
                at += gap
    for _ in range(r):
        left.append(at)
        at += 18
    n = len(left)
    adj = {i: set() for i in range(n)}
    for i in range(n):
        for j in range(i + 1, n):
            if max(left[i], left[j]) <= min(left[i], left[j]) + 20:
                adj[i].add(j)
                adj[j].add(i)
    return adj


def distances(adj, s):
    d, todo = {s: 0}, deque([s])
    while todo:
        v = todo.popleft()
        for w in adj[v]:
            if w not in d:
                d[w] = d[v] + 1
                todo.append(w)
    return d


def verify(A, B, x, y, r, all_pairs):
    """Check one stream. Return the diameter."""
    m = len(x)
    n = 12 * m + r
    need(not set(A) & set(B), "a vertex has two lists")
    need(set(A) | set(B) == set(range(n)), "a list is missing")
    G = {**A, **B}
    for v, nb in G.items():
        need(len(set(nb)) == len(nb) and v not in nb, "malformed list")
        need(len(nb) <= 3, "degree above three")
        need(all(v in G[w] for w in nb), "edge printed at one end only")
    need({v: set(nb) for v, nb in G.items()} == coordinate_graph(x, y, r),
         "lists differ from the interval graph")
    need(sum(map(len, A.values())) == 16 * m - 1, "Alice's volume")
    need(sum(map(len, B.values())) == 16 * m + 2 * r - 1, "Bob's volume")
    d = distances(G, 0)
    need(len(d) == n, "disconnected")
    hits = sum(s & t for s, t in zip(x, y))
    base = 9 * m - 1 + r
    need(d[n - 1] == base + hits, "endpoint distance")
    need((d[n - 1] == base) == (hits == 0), "disjointness threshold")
    need((d[n - 1] - base) % 2 == hits % 2, "parity")
    if all_pairs:
        need(max(max(distances(G, s).values()) for s in G) == d[n - 1],
             "endpoints are not diametral")
    return d[n - 1]


# Ordered upper bound. The state is (current vertex, hops, packed table).

class Ordered:
    def __init__(self, n, p):
        self.n, self.w = n, (n + p - 1) // p
        self.cur = self.hops = self.table = 0
        self.idle = 0        # diagnostic only, not used by the algorithm

    def feed(self, j, v, nb):
        if v // self.w == j:
            step = max([v, *nb]) - v
            need(step <= 3, "increment needs more than two bits")
            self.table |= step << 2 * (v - j * self.w)

    def end_pass(self, j):
        need(self.table.bit_length() <= 2 * self.w, "table too large")
        start = j * self.w
        if start < self.n and self.cur // self.w != j and self.cur != self.n - 1:
            self.idle += 1
        while self.cur // self.w == j and self.cur != self.n - 1:
            step = self.table >> 2 * (self.cur - start) & 3
            need(step > 0, "no right neighbor")
            self.cur += step
            self.hops += 1
        self.table = 0

    def answer(self):
        need(self.cur == self.n - 1, "last vertex not reached")
        return self.hops


def run_ordered(batches, n, p):
    """Return (diameter, states handed over, idle windows)."""
    alg, handed = Ordered(n, p), 0
    for j in range(p):
        for k, batch in enumerate(batches):
            if j or k:
                state = (alg.cur, alg.hops, alg.table)  # all that is communicated
                idle, alg = alg.idle, Ordered(n, p)
                alg.cur, alg.hops, alg.table = state
                alg.idle = idle
                handed += 1
            for v, nb in batch:
                alg.feed(j, v, nb)
        alg.end_pass(j)
    return alg.answer(), handed, alg.idle


def proper_graphs(n):
    """All connected proper interval orders on n vertices, degree at most 3."""
    for steps in product((1, 2, 3), repeat=n - 1):
        R = [i + s for i, s in enumerate(steps)] + [n - 1]
        if max(R) >= n or any(a > b for a, b in zip(R, R[1:])):
            continue
        G = {i: [j for j in range(n) if j != i and
                 max(i, j) <= R[min(i, j)]] for i in range(n)}
        if all(len(nb) <= 3 for nb in G.values()):
            yield G


def rejected(why, f):
    try:
        f()
    except Bad as e:
        need(str(e) == why, f"wrong reason: {e}")
        return
    raise Bad(f"faulty input accepted, expected: {why}")


def main():
    total = 0
    for m in range(1, 7):
        words = list(product((0, 1), repeat=m))
        As = [alice_lists(x) for x in words]
        Bs = [bob_lists(y, 0) for y in words]
        for x, A in zip(words, As):
            for y, B in zip(words, Bs):
                verify(A, B, x, y, 0, m <= 4)
                total += 1
        print(f"m={m}: {4 ** m} pairs, all-pairs diameter {'yes' if m <= 4 else 'no'}",
              flush=True)
    need(total == 5460, "count")
    print("bit-string pairs:", total)

    padded = runs = idle_runs = 0
    for m in (1, 2, 3):
        for r in range(12):
            for x in product((0, 1), repeat=m):
                for y in product((0, 1), repeat=m):
                    A, B = alice_lists(x), bob_lists(y, r)
                    diam = verify(A, B, x, y, r, True)
                    padded += 1
                    n = 12 * m + r
                    two = [list(A.items()), list(B.items())]
                    back = [sorted({**A, **B}.items(), reverse=True)]
                    for p in (1, 2, 3, n, n + 1):
                        got, handed, idle = run_ordered(two, n, p)
                        need(got == diam, "ordered algorithm, two batches")
                        need(handed == 2 * p - 1, "number of states")
                        need(run_ordered(back, n, p)[0] == diam,
                             "ordered algorithm, reverse order")
                        runs += 2
                        idle_runs += idle > 0
    need(padded == 1008, "padded count")
    need(idle_runs > 0, "no window was jumped over")
    print(f"padded graphs (r=0..11): {padded}; ordered runs: {runs}; "
          f"two-batch runs with a skipped window: {idle_runs}")

    small = longest = 0
    for n in range(1, 11):
        for G in proper_graphs(n):
            diam = max(max(distances(G, s).values()) for s in G)
            longest = max([longest] + [max([v, *nb]) - v for v, nb in G.items()])
            for p in range(1, n + 2):
                need(run_ordered([sorted(G.items(), reverse=True)], n, p)[0] == diam,
                     "ordered algorithm, small graph")
            small += 1
    need(longest == 3, "increment three not exercised")
    print(f"all connected proper interval orders, degree <= 3, n <= 10: {small}")

    x, y = (1, 0), (1, 1)
    A, B = alice_lists(x), bob_lists(y, 0)
    one_end = {**A, 10: [v for v in A[10] if v != 8]}
    rejected("edge printed at one end only", lambda: verify(one_end, B, x, y, 0, True))
    bridge = {**A, 4: [v for v in A[4] if v != 3]}
    rejected("edge printed at one end only", lambda: verify(bridge, B, x, y, 0, True))
    # Shortcut a-x' present although u=1, printed at both ends.
    wrong = {**A, 0: A[0] + [2], 2: A[2] + [0]}
    rejected("lists differ from the interval graph",
             lambda: verify(wrong, B, x, y, 0, True))
    # A shortcut between the two owners, which only Alice would know about.
    cross = {**A, 0: A[0] + [3]}
    rejected("edge printed at one end only", lambda: verify(cross, B, x, y, 0, True))
    print("faulty streams rejected: 4")
    print("PASS")


if __name__ == "__main__":
    main()
