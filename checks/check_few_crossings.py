"""Checks Theorem 6(d), Theorem 26 and Proposition 27 of the paper and the steps of their proofs on small and random examples.

Usage: python3 check_few_crossings.py   (Python 3 standard library only, a few seconds)
"""
import random
from fractions import Fraction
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


# ---------------------------------------------------------------- Theorem 26 and Proposition 27
def conflicts(E, bad):
    """the largest number of edges in E that cross one edge (bad = cross), or that are nested with it (bad = nested)"""
    c = dict.fromkeys(E, 0)
    for e, f in combinations(E, 2):
        if bad(e, f):
            c[e] += 1
            c[f] += 1
    return max(c.values(), default=0)


def largest(q):
    """the largest integer l with l (l + 1) <= 2 q"""
    l = 0
    while (l + 1) * (l + 2) <= 2 * q:
        l += 1
    return l


def slope(q, t):
    return Fraction(t + 3, 2) + Fraction(q, t)


def bound(q, t, L):
    return slope(q, t) * (L + 1) + 2 * q


def values(q):
    """the values of t for which the bounds are tested; t = l + 1 is among them"""
    return range(1, largest(q) + 4)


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
            assert all(sum(a <= x <= b for x in counted) <= slope(q, t) * (w + L) / 2 - slope(q, t) + 1 for t in values(q))
        elif p[j] > high:
            empty += len(counted)
        else:
            assert not counted
    assert empty <= q and len(J) <= 2 * s - 1
    assert not J or max(J) - min(J) <= 2 * s - 2 and size <= 2 * s * L + 2 * s - 2
    assert all(count <= s * bound(q, t, L) for t in values(q))


def check_sets(n, P, bad):
    """P = the sets of edges of K_n"""
    k = len(P)
    q = max(conflicts(E, bad) for E in P)
    if bad is cross:
        assert Z24(k, n) <= 6 * q * n * (n - 3)
    for s in range(1, n):
        for L in range(1, n // (2 * s * s) + 1):
            assert all((s * s + (s - 1) ** 2) * L * L <= k * bound(q, t, L) for t in values(q))
            M = s * s * L
            for E in P:
                # vertices 0, ..., M - 1 and M, ..., 2 M - 1; for nested edges the second ones in the opposite order
                G = [(a + 1, b - M + 1 if bad is cross else 2 * M - b) for a, b in E if a < M <= b < 2 * M]
                check_strip(G, q, s, L)


def check_numbers():
    """the statements about c, the graphs after Proposition 8 and the example n = 36 after Theorem 26"""
    for q in range(0, 3000):
        l = largest(q)
        c = slope(q, l + 1)
        assert c == l + 2 + Fraction(2 * q - l * (l + 1), 2 * (l + 1)) and l + 2 <= c < l + 3
        assert (2 * c - 3) ** 2 <= 8 * q + 1 and ((2 * c - 3) ** 2 == 8 * q + 1) == (2 * q == l * (l + 1))
        assert c / (l + 2) <= 1 + Fraction(l, (l + 1) * (l + 2)) <= Fraction(7, 6)
        assert all(slope(q, t) >= c for t in range(1, 2 * l + 4))
    for l in range(0, 9):
        for m in range(l + 1, l + 12):
            G = [(x, y) for x in range(m) for y in range(m) if -((l + 1) // 2) <= y - x <= (l + 2) // 2]
            q = max(sum((x - i) * (y - j) < 0 for x, y in G) for i, j in G)
            assert q <= l * (l + 1) // 2 and len(G) == (l + 2) * m - (l + 2) ** 2 // 4
            assert len(G) <= (l + 2) * m - l - 1
            if l <= 1:
                assert len(G) == (l + 2) * m - l - 1
    # 4 Z_k(n) <= q n (n - 3) for n = 36 and for large n
    for q, k, gamma in ((3, 9, Fraction(9, 40)), (10, 6, Fraction(1, 7))):
        assert Z24(k - 1, 36) > 6 * q * 36 * 33 >= Z24(k, 36) and k == -(-36 // (largest(q) + 2))
        n = 40000
        k = next(k for k in range(1, n) if Z24(k, n) <= 6 * q * n * (n - 3))
        assert abs(Fraction(k, n) - gamma) < Fraction(1, 1000)


def check_others():
    """Proposition 27"""
    for _ in range(150):                                         # (a): the inequality for K_{m,m}
        m, k = random.randint(1, 12), random.randint(1, 4)
        P = [[] for _ in range(k)]
        blocks = random.random() < 0.6
        for a in range(m):
            for b in range(m, 2 * m):
                P[(b - a) * k // (2 * m) if blocks else random.randrange(k)].append((a, b))
        for bad in (cross, nested):
            q = max(conflicts(E, bad) for E in P)
            for s in range(1, m + 1):
                for L in range(1, m // (s * s) + 1):
                    M = s * s * L
                    assert all((s * s + (s - 1) ** 2) * L * L <= k * bound(q, t, L) for t in values(q))
                    for E in P:
                        G = [(a - m + M + 1, b - m + 1 if bad is cross else M - b + m) for a, b in E if a >= m - M and b < m + M]
                        check_strip(G, q, s, L)
    for _ in range(300):                                         # (b)
        n, k = random.randint(2, 20), random.randint(1, 4)
        p = random.random()
        P = [[] for _ in range(k)]
        for a, b in combinations(range(n), 2):
            if random.random() < p:
                P[(b - a - 1) * k // (n - 1) if p > 0.6 else random.randrange(k)].append((a, b))
        q = max(conflicts(E, nested) for E in P)
        for E in P:
            # the two-layer drawing without the last vertex on the first line and the first vertex on the second line
            assert all(a < n - 1 and b > 0 for a, b in E)
            assert max((sum((x - a) * (y - b) < 0 for x, y in E) for a, b in E), default=0) == conflicts(E, nested)
        assert all(sum(map(len, P)) <= k * (slope(q, t) * (n - 2) + 1) for t in values(q))
    for l in range(0, 5):                                        # the graphs after Proposition 27
        for k in range(1, 4):
            d = k * (l + 2)
            for n in range(d + 1, d + 6):
                P = [[(a, b) for a, b in combinations(range(n), 2) if i * (l + 2) < b - a <= (i + 1) * (l + 2)] for i in range(k)]
                assert max(conflicts(E, nested) for E in P) <= l * (l + 1) // 2 and sum(map(len, P)) == d * n - d * (d + 1) // 2
    for q, c in ((2, Fraction(10, 3)), (5, Fraction(9, 2))):     # the graphs for q = 2 and q = 5 at the end of the section
        for k in range(1, 5):
            for n in (24, 37):
                P = []
                for i in range(1, k + 1):
                    D = (lambda x: (-1, 0) if x % 3 == 0 else (-2, -1, 0, 1)) if q == 2 else (lambda x: (-1, 0, 1) if x % 4 == 0 else (-2, -1, 0, 1, 2))
                    P.append([(x, x + d + 5 * i - 2) for x in range(1, n + 1) for d in D(x) if x + d + 5 * i - 2 <= n])
                E = [e for p in P for e in p]
                assert len(set(E)) == len(E) and all(1 <= a < b <= n for a, b in E)
                assert max(conflicts(p, nested) for p in P) <= q
                assert k * c * n >= len(E) >= sum(c * n - 5 - 25 * i for i in range(1, k + 1))
    for l in range(1, 8):                                        # (c)
        q = l * (l + 3) // 2
        assert Fraction(2 * l + 1, 2 * q + 1) < Fraction(2, l + 2) and l + (l + 1) ** 2 == 2 * q + 1
        assert sum(l + 2 - j for j in range(1, l + 1)) == q
        for m in range(1, 3 * l + 16):
            k = (2 * l + 1) * (m - 1) // (2 * q + 1) + 1
            P, R = [[] for _ in range(k)], [[] for _ in range(k)]
            for x in range(m):
                for y in range(m):
                    i = (l * x + (l + 1) * y) // (2 * q + 1)
                    P[i].append((x, m + y))
                    R[i].append((x, 2 * m - 1 - y))              # the second class in the opposite order
            assert max(conflicts(E, cross) for E in P) <= q and max(conflicts(E, nested) for E in R) <= q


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


check_nestings()
print("Theorem 6(d): crossings and nested pairs, all steps of the proof, mean value over 2^(n - 1) drawings: ok")
check_few()
print("Theorem 26: parts (a) to (c), the steps of the proof, the two examples: ok")
check_numbers()
print("The number c, the two-layer graphs with many edges, n = 36: ok")
check_others()
print("Proposition 27: all parts, the steps of the proof, the graphs with many edges: ok")
