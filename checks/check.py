"""Independent checks for the paper "The k-page crossing number of the complete graph".

Python standard library only, all computations in exact integers or fractions. Run:  python3 check.py
The numbering of theorems, lemmas and equations is that of the paper. The program does not use the Lean proof.
"""
import itertools
import random
import time
from fractions import Fraction
from math import comb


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
    """right-hand side of Theorem 6(a)"""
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


def hyperbola_sets(t):
    """the sets R and E_j of Section 5.4 for blocks of length t, as lists of pairs"""
    up = lambda z: (z + t - 1) // t
    side = range(1, 54 * t + 1)
    R = [(i, k) for i in side for k in side if up(i) * up(k) <= 25]
    E = {j: [(i, k) for i in side for k in side if up(i) * up(k) > 25 and (up(i) + up(j)) * (up(k) + up(j)) <= 108] for j in range(1, 6 * t + 1)}
    return R, {j: S for j, S in E.items() if S}


def check_hyperbola():
    """Lemma 13: the numbers a_c in the table and the function Psi"""
    R, E = hyperbola_sets(1)
    assert len(R) == 87 and [len(E[j]) for j in sorted(E)] == [226, 121, 56, 23, 2]
    a = [sum(i <= c for i, _ in R) + sum(i + j == c + 1 for j in E for i, _ in E[j]) for c in range(60)]
    assert a == [0, 53, 69, 76, 82, 87, 87, 87, 90, 86, 86, 90, 88, 86, 88, 86, 88, 89, 86, 87, 88, 86, 87, 88, 89, 90, 91] + [90] * 9 + [88] * 18 + [87] * 6
    s = [155 + sum(a[:c]) - 87 * c for c in range(61)]
    assert min(s) == 0 and s[23:] == sorted(s[23:])
    for t in (1, 2, 3):
        R, E = hyperbola_sets(t)
        assert len(R) == 87 * t * t and sum(map(len, E.values())) == 428 * t ** 3
        assert all((k, i) in set(S) for S in [R] + list(E.values()) for i, k in S) and not any(set(R) & set(S) for S in E.values())
        upto = lambda S: [sum(i <= x for i, _ in S) for x in range(58 * t)]
        NR, NE = upto(R), {j: upto(S) for j, S in E.items()}
        for p in range(56 * t):
            psi2 = 2 * sum(NR[:p]) - len(R) * p + sum(2 * NE[j][max(p - j, 0)] - len(E[j]) for j in E)       # 2 Psi(p)
            c, r = divmod(p, t)
            q = (t - r) * (t - r + 1) * s[c] + (t * (t - 1) + 2 * r * (t - r + 1)) * s[c + 1] + r * (r - 1) * s[c + 2]
            assert psi2 == 87 * t * t * (p - 1) - 651 * t ** 3 + t * q and q >= 0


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


def triangle_free(n):
    """a random graph without triangles"""
    pairs = list(itertools.combinations(range(1, n + 1), 2))
    q = random.random()
    kind = random.randrange(3)
    if kind == 0:                                                # bipartite, random classes
        side = [random.random() < 0.5 for _ in range(n + 1)]
        return {(a, b) for a, b in pairs if side[a] != side[b] and random.random() < q ** 0.2}
    if kind == 1:                                                # bipartite, alternating classes, edges of bounded length
        r = random.randint(1, n)
        return {(a, b) for a, b in pairs if (b - a) % 2 and min(b - a, n - b + a) <= r}
    random.shuffle(pairs)
    G, nb = set(), [set() for _ in range(n + 1)]
    for a, b in pairs:
        if not nb[a] & nb[b] and random.random() < q ** 0.2:
            G.add((a, b))
            nb[a].add(b)
            nb[b].add(a)
    return G


def distribute(G, n, k):
    """the edges on k pages: at random or in blocks of consecutive classes of parallel edges"""
    pages, t, blocks = [set() for _ in range(k)], random.randrange(n), random.random() < 0.6
    for a, b in G:
        pages[(a + b + t) % n * k // n if blocks else random.randrange(k)].add((a, b))
    return pages


def two_layer(h):
    """a two-layer drawing with the 0/1 matrix h: the bound in Proposition 8(b), and the main step of its proof for both classes"""
    a, b = len(h), len(h[0])
    E = [(i, j) for i in range(a) for j in range(b) if h[i][j]]
    q = max((sum((x - i) * (y - j) < 0 for x, y in E) for i, j in E), default=0)
    r = len(E) - a - b - min(a, b)
    assert r <= 0 or r * r <= 2 * q * a * b
    for g in (h, list(zip(*h))):
        deg = [sum(column) for column in zip(*g)]
        for row in g:
            neighbours = [j for j, x in enumerate(row) if x]
            assert sum(deg[j] - 1 for j in neighbours[1:-1]) <= 2 * q
    return q, len(E)


def interval_steps(d):
    """Section 5.5 for the numbers d = [d_1, ..., d_n] of earlier neighbours: twice the sum of the numbers (20), and Step 3 with exact integrals"""
    n, e = len(d), sum(d)
    total, integral, area = 0, 0, 0
    for i in range(n):
        summand = sum(d[i - s] * plus(d[i] - 1 - s) for s in range(1, d[i] + 1))
        x, part = d[i] - 3, 0                                    # p rises from x to x + 1 on the interval that belongs to i
        if x >= 0:
            part = Fraction(x * x, 2) + Fraction(x, 3) + Fraction(1, 12)
            for r in range(1, x + 1):
                y, z = d[i - r] - 3, x - r
                if y >= 0:
                    part += y * z + Fraction(y + z, 2) + Fraction(1, 3)
            area += x + Fraction(1, 2)
        assert part <= Fraction(plus(d[i] - 2) ** 2, 2) + sum(plus(d[i - r] - 2) * plus(d[i] - 2 - r) for r in range(1, d[i] + 1)) <= summand
        total, integral = total + summand, integral + part
    assert 2 * n * n * integral >= area ** 3 and area >= e - Fraction(5 * n, 2)
    if e:
        assert 8 * n * n * Fraction(total, 2) >= 2 * e ** 3 - 15 * e * e * n
    return total


def interval_graphs():
    """Theorem 6(b) and the steps of its proof"""
    for M, w in [(5, 1), (7, 2), (9, 4)]:                        # ladders are interval graphs
        rung = [min(a, 2 * M + 1 - a) for a in range(1, 2 * M + 1)]
        assert ladder(M, w) == {(a, b) for a, b in itertools.combinations(range(1, 2 * M + 1), 2) if max(rung[a - 1], rung[b - 1]) <= min(rung[a - 1], rung[b - 1]) + w}
    for _ in range(300):
        n = random.randint(3, 15)
        left = sorted(random.randint(0, 30) for _ in range(n))
        right = [x + random.randint(0, random.choice([3, 8, 20, 40])) for x in left]
        G = [(h, i) for i in range(n) for h in range(i) if right[h] >= left[i]]
        d = [sum(j == i for _, j in G) for i in range(n)]
        place = random.sample(range(n), n)
        drawn = [tuple(sorted((place[a], place[b]))) for a, b in G]
        last = [0] * n
        for (f, u), (g, v) in itertools.combinations(zip(drawn, G), 2):
            if crosses(f, g):
                last[max(u + v)] += 1
        for i in range(n):                                       # Step 1
            assert 2 * last[i] >= sum(d[i - s] * plus(d[i] - 1 - s) for s in range(1, d[i] + 1))
        interval_steps(d)
        assert 4 * n * n * sum(last) >= len(G) ** 3 - 12 * n * len(G) ** 2
    for _ in range(1500):                                        # Steps 2 and 3 for longer sequences
        d, top, q = [0], random.choice([3, 6, 12, 25]), random.random()
        while len(d) < 60:
            d.append(min(d[-1] + 1, top) if random.random() < q else random.randint(0, d[-1] + 1))
        interval_steps(d[:random.randint(1, 60)])
    print("Theorem 6(b): 300 random drawings of interval graphs and 1500 sequences, all steps of the proof hold")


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
    print("Section 5, ladders with w <= 6: number of edges, degrees, crossings and distance to Theorem 6(a), no error")
    G = {(a, b) for a, b in ladder(8, 2) if 1 < b - a < 15}       # the remark on Abrego and Fernandez-Merchant (2019)
    n, e, r = 16, len(G), 7
    assert e == 44 and r == -(-2 * (e + 1) // (n - 2)) and crossings(G, n) == 125
    assert Fraction(r * (3 * r - 5) * (e + 1) - r * (r - 1) ** 2 * (n - 2), 12) == 126
    w = 40                                                       # for M >= 3 w the number of crossings is a linear function of M
    few = [crossings_fast(ladder(M, w), 2 * M) for M in (3 * w, 3 * w + 1, 3 * w + 2)]
    step = w * (4 * w * w - 2 * w - 1)
    assert few[1] - few[0] == few[2] - few[1] == step
    M = 5000
    n, e, cr = 2 * M, (4 * w + 1) * M - 2 * w * (w + 1), few[0] + (M - 3 * w) * step
    low = Fraction(512 * (e - n) ** 3, 2025 * n * n)
    assert (n, e, cr, round(low)) == (10000, 801720, 1254375740, 1254757446) and cr < low and 16 * e >= 61 * n
    print("Section 5, remark: ladders with fewer crossings than stated in the abstract of 2019 (125 < 126 and 1254375740 < 1254757446)")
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
    for _ in range(3000):                                        # Theorem 6(a)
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
    print("Theorem 6(a), random graphs with maximum degree 4w + 1: 3000 graphs, no error")
    interval_graphs()
    for _ in range(3000):                                        # Proposition 8
        n, q = random.randint(2, 24), random.random()
        side = [random.random() < 0.5 for _ in range(n + 1)] if random.random() < 0.5 else [a <= n // 2 for a in range(n + 1)]
        G = {(a, b) for a, b in itertools.combinations(range(1, n + 1), 2) if side[a] and not side[b] and random.random() < q}
        assert all(12 * crossings_fast(G, n) >= 6 * d * d * len(G) - d * (d + 1) * (2 * d + 1) * n for d in range(n + 1))
    print("Proposition 8(a), random graphs without vertices that have neighbours on both sides: 3000 graphs, no error")
    count = 0
    for a, b in [(1, 1), (1, 4), (2, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 4)]:
        for bits in range(1 << a * b):
            two_layer([[bits >> i * b + j & 1 for j in range(b)] for i in range(a)])
            count += 1
    for _ in range(3000):
        a, b, p, s = random.randint(2, 9), random.randint(2, 9), random.random(), random.randint(1, 9)
        two_layer([[int(random.random() < p and abs(i * b - j * a) <= s * max(a, b)) for j in range(b)] for i in range(a)])
    for s in range(1, 7):
        for M in (3 * s, 20):
            q, e = two_layer([[int(abs(i - j) <= s) for j in range(M)] for i in range(M)])
            assert q <= s * (2 * s - 1) and e == (2 * s + 1) * M - s * (s + 1)
    print(f"Proposition 8(b): all {count} two-layer drawings with small classes, 3000 random ones and ladder-like graphs, no error")

    check_hyperbola()                                            # Theorem 5
    assert 400 * 87 ** 3 >= 23 * 27 * 651 ** 2
    print(f"Lemma 13, the table and the function Psi for t = 1, 2, 3: no error, constant {4 * 87 ** 3 / (27 * 651 ** 2):.5f}")
    for run in range(600):
        t, n = random.randint(1, 3), random.randint(2, 60)
        if run % 3 == 0:
            M, w = random.randint(8, 60), random.randint(1, 14)
            G, n = ladder(M, w), 2 * M
        elif run % 3 == 1:
            r = random.randint(1, n)
            G = {(a, b) for a, b in itertools.combinations(range(1, n + 1), 2) if min(b - a, n - b + a) <= r}
        else:
            q = random.random()
            G = {(a, b) for a, b in itertools.combinations(range(1, n + 1), 2) if random.random() < q}
        c, e = crossings_fast(G, n), len(G)
        assert c >= max(87 * t * t * (e - n) - 651 * t ** 3 * n for t in range(12)) and 100 * n * n * c + 200 * n * e * e >= 23 * e ** 3
    print("Lemma 13 and Theorem 5, random graphs and ladders: 600 graphs, no error")

    least = None
    for _ in range(4000):                                        # Theorem 14
        n, k = random.randint(3, 24), random.randint(1, 4)
        G = triangle_free(n)
        cr = sum(crossings_fast(page, n) for page in distribute(G, n, k))
        for m in range(1, (n - 1) // 2 + 1):
            gap = cr - (comb(m, 2) * len(G) - Fraction(m * (m + 1) * (2 * m + 1) * n, 24) - k * n * comb(m + 1, 3) + 3 * k * comb(m + 2, 4))
            assert gap >= 0
            least = min(gap / n, least or gap)
    print(f"Theorem 14, random drawings of graphs without triangles: 4000 drawings, no error, smallest difference {float(least):.2f} n")
    for _ in range(60):                                          # the drawing D' in the proof of Theorem 15
        a, b, k = random.choice([(1, 1, 2), (1, 2, 2), (2, 2, 2), (2, 1, 3), (2, 2, 3), (2, 3, 2), (3, 3, 2), (1, 4, 3)])
        n, side = a + b, [None] + random.sample([True] * a + [False] * b, a + b)
        pages = distribute({(i, j) for i, j in itertools.combinations(range(1, n + 1), 2) if side[i] != side[j]}, n, k)
        copies, last = {}, 0
        for i in range(1, n + 1):
            size = b * k if side[i] else a * k
            copies[i], last = range(last + 1, last + size + 1), last + size
        assert last == 2 * a * b * k
        cr = sum(crossings_fast({(x, y) for i, j in page for x in copies[i] for y in copies[j]}, last) for page in pages)
        common = {True: 0, False: 0}                             # pairs of edges on the same page with a common end in A or B
        for page in pages:
            for f, g in itertools.combinations(page, 2):
                for v in set(f) & set(g):
                    common[side[v]] += 1
        old = sum(crossings(page, n) for page in pages)
        assert common[True] <= a * comb(b, 2) and common[False] <= b * comb(a, 2)
        assert cr == (a * b * k * k) ** 2 * old + common[True] * comb(b * k, 2) * (a * k) ** 2 + common[False] * comb(a * k, 2) * (b * k) ** 2 + a * b * comb(a * k, 2) * comb(b * k, 2)
    print("Section 6, drawings of K_{a,b} in which every vertex is replaced by copies: 60 drawings, number of crossings as in the paper")
    positive, least = 0, None
    for run in range(4000):                                      # Theorem 15
        size = (1, 10) if run % 10 else (25, 40)
        a, b, k = random.randint(*size), random.randint(*size), random.randint(2, 5)
        n = a + b
        if random.random() < 0.5:
            side = [None] + random.sample([True] * a + [False] * b, n)
        else:                                                    # the classes are spread evenly
            side = [None] + [i * a // n > (i - 1) * a // n for i in range(1, n + 1)]
        pages = distribute({(i, j) for i, j in itertools.combinations(range(1, n + 1), 2) if side[i] != side[j]}, n, k)
        cr = sum(crossings_fast(page, n) for page in pages)
        low = Fraction((4 * k - 1) * a * a * b * b, 24 * k ** 3) - Fraction(a * b * (n - 1), 4)
        assert cr >= low
        if low > 0:
            positive, least = positive + 1, min(cr / low, least or cr / low)
    print(f"Theorem 15, random drawings of K_{{a,b}}: 4000 drawings, no error; in {positive} cases the bound is positive, smallest quotient {float(least):.2f}")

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
