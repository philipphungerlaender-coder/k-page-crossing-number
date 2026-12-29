"""Checks Theorem 6(d) and Theorem 26 of the paper and the steps of their proofs on small and random examples.

Usage: python3 check_few_crossings.py   (Python 3 standard library only, a few seconds)
"""
import math
import random
from itertools import combinations, product

random.seed(26)


def cross(e, f):
    """edges as pairs a < b of positions"""
    (a, b), (c, d) = e, f
    return a < c < b < d or c < a < d < b


def nested(e, f):
    (a, b), (c, d) = e, f
    return a < c and d < b or c < a and b < d


def F(r, n):
    return r * (r - 1) * (r - 2) * (2 * n - 3 - r)


def Z24(k, n):
    """24 Z_k(n)"""
    return (n % k) * F(n // k + 1, n) + (k - n % k) * F(n // k, n)


# ---------------------------------------------------------------- Theorem 6(d)
def g(x, y):
    return x * y - min(x, y)


def S(d):
    n = len(d)
    return sum(g(d[i], max(0, d[j] - (j - i))) for i in range(n) for j in range(i + 1, n))


def check_nestings():
    for _ in range(300):
        n = random.randint(2, 22)
        p = random.choice((random.random(), 1))
        E = [e for e in combinations(range(n), 2) if random.random() < p]
        if random.random() < 0.4:
            w = random.randint(1, 6)
            E = [e for e in E if e[1] - e[0] <= w]
        total = sum(cross(e, f) or nested(e, f) for e, f in combinations(E, 2))
        d = [sum(b == j for _, b in E) for j in range(n)]
        s = S(d)
        assert total >= s
        # the exchange steps
        while True:
            i = next((i for i in range(n - 1) if d[i + 1] > d[i] + 1), None)
            if i is None:
                break
            d[i], d[i + 1] = d[i + 1] - 1, d[i] + 1
            assert all(d[t] <= t for t in range(n))
            assert S(d) <= s
            s = S(d)
        e = len(E)
        # the end of the proof: twice the sum in the proof of (b), the two sides of the comparison in Step 3, and the bound
        pos = lambda x: max(0, x)
        assert sum(d) == e and s >= sum(d[i - r] * pos(d[i] - 1 - r) for i in range(n) for r in range(1, d[i] + 1))
        assert 2 * s >= sum(pos(d[i] - 2) ** 2 + 2 * sum(pos(d[i - r] - 2) * pos(d[i] - 2 - r) for r in range(1, d[i] + 1)) for i in range(n))
        assert 2 * n * n * s >= (e - 2.5 * n) ** 3 - 1e-6
        assert 2 * n * n * total + 12 * n * e * e >= e ** 3
    # the mean value over the 2^(n - 1) drawings in which every vertex after the first one is put at one of the two ends
    for _ in range(40):
        n = random.randint(4, 8)
        E = [e for e in combinations(range(n), 2) if random.random() < 0.6]
        total = sum(cross(e, f) or nested(e, f) for e, f in combinations(E, 2))
        count = 0
        for side in product((-1, 1), repeat=n - 1):
            pos = [0] + [side[v - 1] * v for v in range(1, n)]
            G = [tuple(sorted((pos[a], pos[b]))) for a, b in E]
            count += sum(cross(e, f) for e, f in combinations(G, 2))
        assert 2 * count == 2 ** (n - 1) * total


# ---------------------------------------------------------------- Theorem 26
def conflicts(E, bad):
    """the largest number of edges in E that cross one edge (bad = cross), or that are nested with it (bad = nested)"""
    c = dict.fromkeys(E, 0)
    for e, f in combinations(E, 2):
        if bad(e, f):
            c[e] += 1
            c[f] += 1
    return max(c.values(), default=0)


def bound(q, L):
    return (math.sqrt(2 * q) + 3) * (L + 1) + 2 * q


def check_strip(G, q, s, L):
    """the proof of (b) and (c) for one page: G contains the pairs (x, y) with 1 <= x, y <= M for its edges a_x b_y"""
    M = s * s * L
    E = lambda j, p: sum(x < p and y <= j * L for x, y in G)
    p = [max(t for t in range(1, M + 1) if E(j, t) <= q) for j in range(s * s + 1)]
    assert p[0] == M and all(p[j] >= p[j + 1] for j in range(s * s))
    J, empty, size, count = [], 0, 0, 0
    for j in range(1, s * s + 1):
        block = [(x, y) for x, y in G if (j - 1) * L < y <= j * L]
        assert all(x <= p[j - 1] for x, _ in block)
        assert sum(x < p[j] for x, _ in block) <= q
        low, high = (j - s) * L + 1, (j + s - 1) * L
        counted = [x for x, _ in block if low <= x <= high]
        count += len(counted)
        a, b = max(low, p[j]), min(high, p[j - 1])
        if a <= b:
            J.append(j)
            w = b - a + 1
            size += w + L
            assert sum(a <= x <= b for x in counted) <= math.sqrt(2 * q * w * L) + w + L + min(w, L) + 1e-9
        elif p[j] > high:
            empty += len(counted)
        else:
            assert not counted
    assert empty <= q and len(J) <= 2 * s - 1
    assert not J or max(J) - min(J) <= 2 * s - 2 and size <= 2 * s * L + 2 * s - 2
    assert count <= s * bound(q, L) + 1e-9


def check_sets(n, P, bad):
    """P = the sets of edges of K_n"""
    k = len(P)
    q = max(conflicts(E, bad) for E in P)
    if bad is cross:
        assert Z24(k, n) <= 6 * q * n * (n - 3)
    for s in range(1, n):
        for L in range(1, n // (2 * s * s) + 1):
            assert (s * s + (s - 1) ** 2) * L * L <= k * bound(q, L) + 1e-9
            M = s * s * L
            for E in P:
                # vertices 0, ..., M - 1 and M, ..., 2 M - 1; for nested edges the second ones in the opposite order
                G = [(a + 1, b - M + 1 if bad is cross else 2 * M - b) for a, b in E if a < M <= b < 2 * M]
                check_strip(G, q, s, L)


def check_few():
    # the two examples: l + 2 consecutive classes, l + 2 consecutive differences
    for l in range(0, 6):
        for n in range(l + 3, 3 * l + 14):
            for t in range(n):
                assert conflicts([(a, b) for a, b in combinations(range(n), 2) if (a + b - t) % n < l + 2], cross) <= l * (l + 1) // 2
                assert conflicts([(a, b) for a, b in combinations(range(n), 2) if t < b - a <= t + l + 2], nested) <= l * (l + 1) // 2
    for n in range(3, 25):
        for k in range(1, n // 2 + 2):
            classes, differences = [[] for _ in range(k)], [[] for _ in range(k)]
            for a, b in combinations(range(n), 2):
                classes[(a + b) % n * k // n].append((a, b))
                differences[(b - a - 1) * k // (n - 1)].append((a, b))
            check_sets(n, classes, cross)
            check_sets(n, differences, nested)
    # random sets
    for _ in range(100):
        n = random.randint(4, 18)
        P = [[] for _ in range(random.randint(1, 5))]
        for e in combinations(range(n), 2):
            random.choice(P).append(e)
        check_sets(n, P, cross)
        check_sets(n, P, nested)
    # arbitrary graphs with few nested edges
    for _ in range(100):
        n = random.randint(3, 20)
        E = [e for e in combinations(range(n), 2) if random.random() < 0.4]
        assert len(E) <= (math.sqrt(2 * conflicts(E, nested)) + 3) * n


check_nestings()
print("Theorem 6(d): crossings and nested pairs, all steps of the proof, mean value over 2^(n - 1) drawings: ok")
check_few()
print("Theorem 26: all three parts, the steps of the proof, the two examples: ok")
