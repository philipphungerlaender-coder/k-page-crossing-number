"""Independent checks for the paper "The k-page crossing number of the complete graph".

Python standard library only, all computations in exact integers or fractions. Run:  python3 check.py
The numbering of theorems, lemmas and equations is that of the paper. The program does not use the Lean proof.
"""
import itertools
import random
import re
import time
from fractions import Fraction
from math import comb
from pathlib import Path


def F(r, n):
    return Fraction(r * (r - 1) * (r - 2) * (2 * n - 3 - r), 24)


def Z(k, n):
    m, s = divmod(n, k)
    return s * F(m + 1, n) + (k - s) * F(m, n)


def plus(t):
    return t if t > 0 else 0


def crossings(edges, n):
    """number of crossings of a graph with vertices 1..n on one page; edges is a set of pairs (a, b), a < b"""
    return sum((a, c) in edges and (b, d) in edges for a, b, c, d in itertools.combinations(range(1, n + 1), 4))


def crosses(f, g):
    (a, c), (b, d) = min(f, g), max(f, g)
    return a < b < c < d


def check_page(G, n):
    """Section 2 for one graph G with vertices 1..n"""
    K = list(itertools.combinations(range(1, n + 1), 2))
    ell = {f: f[1] - f[0] - 1 for f in K}
    o = {f: n - 2 - ell[f] for f in K}
    x = {(a, b): sum((a, c) in G for c in range(b + 1, n + 1)) for a, b in K}
    y = {(a, b): sum((c, b) in G for c in range(1, a)) for a, b in K}
    z = {f: 0 if f in G else ell[f] for f in K}
    # L from the definition: c is on the left side if the triangle a, b, c is counterclockwise
    L = {}
    for a, b in K:
        left = 0
        for c in range(1, n + 1):
            if c not in (a, b):
                u, w = min(a, b, c), max(a, b, c)      # longest edge
                left += ((u, w) in G) == (not a < c < b)
        L[a, b] = left
    assert all(L[f] == x[f] + y[f] + z[f] for f in K)                                              # (2)
    R = {f: n - 2 - L[f] for f in K}
    cr = crossings(G, n)
    assert 2 * cr == sum(ell[f] * o[f] for f in K) + sum(ell[f] * o[f] for f in G) - sum(L[f] * R[f] for f in K)   # Lemma 9
    for a in range(1, n):                                                                          # (R)
        assert sorted(x[a, b] + z[a, b] for b in range(a + 1, n + 1)) == list(range(n - a))
    for b in range(2, n + 1):                                                                      # (C)
        assert sorted(y[a, b] + z[a, b] for a in range(1, b)) == list(range(b - 1))
    for i in range(n + 2):
        SL = sum(plus(i - L[f]) for f in K)
        assert sum(plus(i - ell[f]) for f in K) <= SL + sum(min(ell[f], i) for f in G)              # Lemma 10 (a)
        if i <= n - 2:
            assert sum(plus(i - o[f]) for f in K) + sum(plus(i - o[f]) for f in K if f not in G) <= SL   # Lemma 10 (b)
        if 2 * i <= n - 2:                                                                         # (7)
            A = sum(min(L[f], R[f], i) for f in K)
            B = sum(min(ell[f], o[f], i) for f in K)
            Y = sum(min(ell[f], o[f], i) for f in G)
            P = sum(plus(i - ell[f]) for f in K)
            Q = sum(plus(i - o[f]) for f in K)
            assert A <= B + Y and A <= B + P - 2 * Q
    for m in range(1, (n - 1) // 2 + 1):                                                           # Theorem 2
        assert cr >= bound(G, n, m)


def weight(f, n, m):
    l = f[1] - f[0] - 1
    return sum(min(l, n - 2 - l, i) for i in range(m))


def bound(G, n, m):
    return sum(weight(f, n, m) for f in G) - n * comb(m + 1, 3) + 3 * comb(m + 2, 4)


def strip(n, classes):
    return {(a, b) for a, b in itertools.combinations(range(1, n + 1), 2) if (a + b) % n in classes}


def ladder(M, w):
    """the ladder with M rungs of Section 5"""
    rung = lambda a: a if a <= M else 2 * M + 1 - a
    return {(a, b) for a, b in itertools.combinations(range(1, 2 * M + 1), 2) if abs(rung(a) - rung(b)) <= w}


def book(n, k, S, t):
    """the drawing D of Section 5: a list with the edges of every page"""
    f, pages = 2 * S + 1, [set() for _ in range(k)]
    for a, b in itertools.combinations(range(1, n + 1), 2):
        if b - a <= S:
            pages[(b - a) % k].add((a, b))
        elif t < a + b <= t + k * f:
            pages[(a + b - t - 1) // f].add((a, b))
    return pages


def degrees(edges, n):
    return [sum(v in f for f in edges) for v in range(1, n + 1)]


def degree_bound(n, e, w):
    """right-hand side of Theorem 6"""
    return 4 * w * w * e - Fraction(w * (12 * w * w + 6 * w + 1) * n, 2) + Fraction(w * (w + 1) * (2 * w + 1) ** 2, 4)


def crossings_fast(edges, n):
    """number of crossings, counted by the two vertices in the middle"""
    behind = [[0] * (n + 2) for _ in range(n + 2)]     # behind[b][c]: neighbours of b behind c
    before = [[0] * (n + 2) for _ in range(n + 2)]     # before[c][b]: neighbours of c before b
    for b in range(1, n + 1):
        for c in range(n - 1, b, -1):
            behind[b][c] = behind[b][c + 1] + ((b, c + 1) in edges)
        for a in range(2, b):
            before[b][a] = before[b][a - 1] + ((a - 1, b) in edges)
    return sum(before[c][b] * behind[b][c] for b in range(1, n + 1) for c in range(b + 1, n + 1))


def read_table():
    """the numbers in KPageCrossing/Table.lean"""
    text = (Path(__file__).resolve().parent.parent / "KPageCrossing" / "Table.lean").read_text(encoding="utf-8")
    return {name: [int(x) for x in body.split(",")] for name, body in re.findall(r"def (\w+) : List Nat := \[([^\]]*)\]", text)}


def table_ok(h, v, alpha, beta):
    """conditions (15) and (16) for integers h[i] and v[m][i] that are constant behind the last entry"""
    K, J = len(h) - 1, len(v)
    assert all(len(u) == K + 1 and all(s <= t for s, t in zip(u, u[1:])) for u in v)
    different = [v[m] for m in range(J) if m == 0 or v[m] is not v[m - 1]]
    for i in range(K + 1):
        for k in range(i, K + 1):
            assert h[i] + h[k] <= i * k
            for u in different:
                assert u[i] + u[k] <= i * k and h[i] + h[k] + u[i] + u[k] <= i * k
    total = 0
    for c in range(K + J + 1):
        assert total + sum(v[m][min(max(c - m - 1, 0), K)] for m in range(J)) >= alpha * c - beta
        total += h[min(c, K)]
    assert h[K] >= alpha                                         # so the last condition holds for all larger c, too


def exact(n, k):
    """minimum number of crossings over all k-page drawings of K_n by exhaustive search with bounding"""
    diagonals = [(a, b) for a, b in itertools.combinations(range(n), 2) if 2 <= b - a <= n - 2]
    before = [[j for j, (c, d) in enumerate(diagonals[:i]) if a < c < b < d or c < a < d < b] for i, (a, b) in enumerate(diagonals)]
    page = [0] * len(diagonals)
    best = [int(Z(1, n)) + 1]

    def search(i, used, total):
        if total >= best[0]:
            return
        if i == len(diagonals):
            best[0] = total
            return
        for p in range(min(used + 1, k)):
            page[i] = p
            search(i + 1, max(used, p + 1), total + sum(page[j] == p for j in before[i]))

    search(0, 0, 0)
    return best[0]


def main():
    random.seed(2026)
    start = time.time()

    count = 0
    for n in range(3, 7):
        K = list(itertools.combinations(range(1, n + 1), 2))
        for bits in range(1 << len(K)):
            check_page({f for i, f in enumerate(K) if bits >> i & 1}, n)
            count += 1
    print(f"Section 2, all graphs with 3 to 6 vertices: {count} graphs, no error")

    count = 0
    for n in range(7, 22):
        K = list(itertools.combinations(range(1, n + 1), 2))
        for _ in range(100):
            q = random.random()
            check_page({f for f in K if random.random() < q}, n)
            count += 1
    print(f"Section 2, random graphs with 7 to 21 vertices: {count} graphs, no error")

    for k in range(2, 40):                                       # Section 3, the two forms of Z_k(n)
        for n in range(1, 400):
            m = (n - 1) // k
            assert Z(k, n) == Fraction(m * (m - 1) * (6 * n * (n - 1) - 4 * (k + 1) * (m + 1) * n + 3 * k * (m + 1) * (m + 2)), 24)
            assert Z(k, n) == comb(m, 2) * comb(n, 2) - (k + 1) * n * comb(m + 1, 3) + 3 * k * comb(m + 2, 4)
    print("Section 3, formulas for Z_k(n): k < 40, n < 400, no error")

    count = 0
    for n in range(3, 15):                                       # Section 4
        for k in range(1, 6):
            m, s = divmod(n, k)
            for t in range(n):
                total, c = 0, t
                for p in range(k):
                    r = m + 1 if p < s else m
                    total += crossings(strip(n, {(c + j) % n for j in range(r)}), n)
                    c += r
                assert total == Z(k, n)
                count += 1
        for m in range(1, (n - 1) // 2 + 1):
            for r in (m, m + 1):
                strips = [strip(n, {(t + j) % n for j in range(r)}) for t in range(n)]
                assert all(crossings(G, n) == bound(G, n, m) for G in strips)
                assert sum(crossings(G, n) for G in strips) == n * F(r, n)
    print(f"Section 4, {count} drawings of K_n with n <= 14 and k <= 5: exactly Z_k(n) crossings; equality in Theorem 2")

    G = {f for f in itertools.combinations(range(1, 13), 2) if random.random() < 0.6}
    assert crossings_fast(G, 12) == crossings(G, 12)
    count = 0
    for k, S, n in [(1, 1, 40), (1, 3, 100), (2, 1, 60), (2, 2, 150), (2, 3, 200), (3, 1, 120), (3, 2, 200), (4, 1, 160), (5, 1, 200)]:
        for t in (n, n - k * S, n // 2):                         # Lemma 12 and Proposition 4
            pages = book(n, k, S, t)
            cr, e = sum(crossings_fast(G, n) for G in pages), sum(map(len, pages))
            most = n * (Fraction(S * (S - 1) * (2 * S - 1), 6 * k) + Fraction((k - 1) * S * (S - 1), 2 * k) + Fraction(S * (S - 1) * (2 * S + 1), 2) + Fraction(k * S * (4 * S * S - 1), 6))
            assert cr <= most <= Fraction((2 * k + 1) * (k + 1), 3 * k) * n * S ** 3
            if t == n:
                f = 2 * S + 1
                assert 2 * e >= 2 * (k + 1) * S * n + k * n - 2 * S * S - k * f * (k * f + S) and e <= (S + k * f) * n
                if e >= (k + 1) * S * n:
                    assert 3 * k * (k + 1) ** 2 * n * n * cr <= (2 * k + 1) * e ** 3
                    count += 1
    assert count >= 5
    small = book(16, 3, 1, 14)
    assert [crossings_fast(G, 16) for G in small] == [crossings(G, 16) for G in small]
    print("Lemma 12 and Proposition 4: drawings with k <= 5 pages, no error")
    for w in range(1, 7):                                        # ladders
        for M in range(w, 2 * w * (w + 1) + 3):
            G, n = ladder(M, w), 2 * M
            assert book(n, 1, w, 2 * M - w) == [G]
            e, cr = len(G), crossings_fast(G, n)
            assert e == (4 * w + 1) * M - 2 * w * (w + 1) and cr <= M * w * (4 * w * w - 2 * w - 1) <= 4 * M * w ** 3
            if M >= 2 * w * (w + 1):
                assert e >= 4 * w * M and 4 * n * n * cr <= e ** 3
            assert max(degrees(G, n)) <= 4 * w + 1
            assert degree_bound(n, e, w) <= cr <= degree_bound(n, e, w) + 8 * w ** 3 * (w + 1)
    print("Section 5, ladders with w <= 6: number of edges, degrees, crossings and distance to Theorem 6, no error")
    for w in range(1, 7):                                        # Proposition 7
        for M in (w, w + 1, 2 * w, 3 * w, 5 * w):
            G = ladder(M, w)
            most = max(sum(crosses(f, g) for g in G) for f in G)
            assert most <= w * (3 * w - 2) and (M < 5 * w or most == w * (3 * w - 2))
    print("Proposition 7: ladders with w <= 6, every edge is crossed at most w(3w - 2) times")

    for d in range(8):                                           # inequality (12)
        for x in range(20):
            for y in range(20):
                T = plus(x + y - d) ** 2 - plus(x - d) ** 2 - plus(y - d) ** 2
                assert 2 * x * y >= T >= 0 and 2 * x * y >= d * d - plus(d - x) ** 2 - plus(d - y) ** 2 + T
    for _ in range(3000):                                        # Theorem 6
        w = random.randint(1, 4)
        n = random.randint(w, 30)
        pairs = list(itertools.combinations(range(1, n + 1), 2))
        if random.random() < 0.5:
            random.shuffle(pairs)
        else:
            pairs.sort(key=lambda f: min(f[1] - f[0], n - f[1] + f[0]) + 3 * random.random())
        G, deg = set(), [0] * (n + 1)
        for a, b in pairs:
            if deg[a] <= 4 * w and deg[b] <= 4 * w and random.random() < 0.95:
                G.add((a, b))
                deg[a] += 1
                deg[b] += 1
        assert crossings_fast(G, n) >= degree_bound(n, len(G), w)
    print("Theorem 6, random graphs with maximum degree 4w + 1: 3000 graphs, no error")
    for _ in range(3000):                                        # Proposition 8
        n, q = random.randint(2, 24), random.random()
        side = [random.random() < 0.5 for _ in range(n + 1)] if random.random() < 0.5 else [a <= n // 2 for a in range(n + 1)]
        G = {(a, b) for a, b in itertools.combinations(range(1, n + 1), 2) if side[a] and not side[b] and random.random() < q}
        assert all(12 * crossings_fast(G, n) >= 6 * d * d * len(G) - d * (d + 1) * (2 * d + 1) * n for d in range(n + 1))
    print("Proposition 8, random graphs without vertices that have neighbours on both sides: 3000 graphs, no error")

    T = read_table()                                             # Theorem 5
    h = [x - 6144 for x in T["tabH"]]
    v1, v2, v3 = ([x - v0 for x in T[name]] for name, v0 in (("tabV1", 22024), ("tabV2", 7475), ("tabV3", 2581)))
    table_ok(h, [v1] * 14 + [v2] * 14 + [v3] * 18, 6144, 546231)
    A, B = 2 * 6144, 2 * 546231
    assert 400 * A ** 3 >= 23 * 27 * B * B
    print(f"Theorem 5, conditions (15) and (16) for the {4 * len(h)} numbers in Table.lean: no error, constant {4 * A ** 3 / (27 * B * B):.4f}")
    h = [x - 24 for x in [0, 17, 24, 28, 31, 34, 36, 38, 39, 40, 41, 42, 43, 44, 45, 43, 45, 47, 44, 45, 46, 47, 48]]
    v = [x - 39 for x in [0, 5, 16, 24, 32, 39, 44, 49, 53, 57, 60, 63, 65, 67, 68, 72, 72, 72, 77, 77, 77, 77, 77]]
    table_ok(h, [v, v], 24, 162)                                 # a small table, for Lemma 13
    least = None
    for run in range(600):
        t, n = random.randint(1, 3), random.randint(2, 60)
        if run % 3 == 0:
            M, w = random.randint(8, 60), 4 * t
            G, n = ladder(M, w), 2 * M
        elif run % 3 == 1:
            r = random.randint(1, n)
            G = {f for f in itertools.combinations(range(1, n + 1), 2) if min(f[1] - f[0], n - f[1] + f[0]) <= r and random.random() < 0.95}
        else:
            q = random.random()
            G = {f for f in itertools.combinations(range(1, n + 1), 2) if random.random() < q}
        gap = crossings_fast(G, n) - (48 * t * t * len(G) - 324 * t ** 3 * n)
        assert gap >= 0
        least = min(gap / (t ** 3 * n), least or gap)
    print(f"Lemma 13 with a small table, random graphs and ladders: 600 graphs, no error, smallest difference {least:.1f} t^3 n")

    for n, k in [(5, 2), (6, 2), (7, 2), (8, 2), (7, 3), (8, 3)]:
        assert exact(n, k) == Z(k, n)
    print("exhaustive search for K_n: agrees with Z_k(n) for k = 2, n <= 8 and k = 3, n = 7, 8")

    # Table 1 of de Klerk, Pasechnik and Salazar, arXiv:1207.5701
    table = {3: {7: 2, 8: 5, 9: 9, 10: 20, 11: 34, 12: 51, 13: 83, 14: 121, 15: 165}, 4: {9: 3, 10: 7, 11: 12, 12: 18, 13: 34}, 5: {11: 4, 12: 9}}
    for k, row in table.items():
        assert all(Z(k, n) == v for n, v in row.items())
    print("values computed by de Klerk, Pasechnik and Salazar: agree with Z_k(n)")

    count = 0
    while count < 1000:                                          # Theorem 3
        n, k, q = random.randint(5, 14), random.randint(1, 3), random.random()
        pages = [set() for _ in range(k)]
        for f in itertools.combinations(range(1, n + 1), 2):
            if random.random() < q:
                random.choice(pages).add(f)
        e, M = sum(map(len, pages)), (k + 1) * n
        if e >= M:
            assert sum(crossings(G, n) for G in pages) * 3 * M * M >= e * (e - M) * (2 * e - M)
            count += 1
    print(f"Theorem 3, random drawings: {count} drawings, no error")
    print(f"all checks passed ({time.time() - start:.0f} seconds)")


if __name__ == "__main__":
    main()
