"""Independent checks for the paper "The k-page crossing number of the complete graph".

Python standard library only, all computations in exact integers or fractions. Run:  python3 check.py
The numbering of theorems, lemmas and equations is that of the paper. The program does not use the Lean proof. The numbers in Table 4 come from staircases.py.
"""
import itertools
import random
import time
from fractions import Fraction
from math import comb

from staircases import TABLE, difference, in_B, numbers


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


def block_sets(B, M, t):
    """the sets R and E_j of Section 5.4 for blocks of length t, as lists of pairs"""
    side = range((M + 1) * t)
    R = [(i, k) for i in side for k in side if (i // t, k // t) in B]
    E = {}
    for j in range(1, M * t + 1):
        J = (j + t - 1) // t
        E[j] = [(i, k) for i in side for k in side if (i // t, k // t) not in B and (i // t + J) * (k // t + J) <= M]
    return R, {j: S for j, S in E.items() if S}


def check_lemma_13(B, M, blocks):
    """the numbers a_c, L, D and s by definition, and the function Psi for blocks of the given lengths"""
    R, E = block_sets(B, M, 1)
    L, D = len(R), sum(map(len, E.values()))
    a = [sum(i < c for i, _ in R) + sum(i + j == c for j in E for i, _ in E[j]) for c in range(M + 4)]
    s0 = max(L * c - sum(a[:c]) for c in range(M + 5))
    s = [s0 + sum(a[:c]) - L * c for c in range(M + 5)]
    mu = D + 2 * s0 - L
    assert a[0] == 0 and min(s) == 0 and a[M + 1:] == [L] * 3
    for t in blocks:
        R, E = block_sets(B, M, t)
        assert len(R) == L * t * t and sum(map(len, E.values())) == D * t ** 3
        assert all((k, i) in set(S) for S in [R] + list(E.values()) for i, k in S) and not any(set(R) & set(S) for S in E.values())
        upto = lambda S: [sum(i < x for i, _ in S) for x in range((M + 2) * t + 1)]
        NR, NE = upto(R), {j: upto(S) for j, S in E.items()}
        for p in range((M + 2) * t):
            psi2 = 2 * sum(NR[:p]) - len(R) * p + sum(2 * NE[j][max(p - j, 0)] - len(E[j]) for j in E)       # 2 Psi(p)
            c, r = divmod(p, t)
            q = (t - r) * (t - r + 1) * s[c] + (t * (t - 1) + 2 * r * (t - r + 1)) * s[c + 1] + r * (r - 1) * s[c + 2]
            assert psi2 == L * t * t * (p - 1) - mu * t ** 3 + t * q and q >= 0
    return L, D, s0, mu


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
    """a two-layer drawing with the 0/1 matrix h: the bound in Proposition 8(b) for many t, and the steps of its proof for both classes"""
    E = [(i, j) for i, row in enumerate(h) for j, x in enumerate(row) if x]
    q = max((sum((x - i) * (y - j) < 0 for x, y in E) for i, j in E), default=0)
    for g in (h, list(zip(*h))):
        a, b = len(g), len(g[0])
        r, first = [0] * b, 0                                    # r[j] = number of edges at j that are not the first edge at their other end
        for row in g:
            neighbours = [j for j, x in enumerate(row) if x]
            first += bool(neighbours)
            for j in neighbours[1:]:
                r[j] += 1
        assert len(E) == first + sum(r) and r[0] == 0 and sum(x * (x - 1) for x in r) <= 2 * (a - 1) * q
        for t in range(1, 2 * a + 3):
            assert t * sum(r) <= (a - 1) * q + (b - 1) * (t * (t + 1) // 2)
            assert 2 * t * len(E) <= 2 * t * a + 2 * (a - 1) * q + (b - 1) * t * (t + 1)
        s = len(E) - a - b + 1
        assert s <= 0 or s * s <= 2 * q * (a - 1) * (b - 1)
    return q, len(E)


def interval_steps(d):
    """Section 5.5 for the numbers d = [d_1, ..., d_n] of earlier neighbours: twice the sum of the numbers in Step 1, and Step 3 with exact integrals"""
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


def largest_end(Q, place):
    """Section 5.5 for a graph with the vertices 1, ..., n (n = len(Q) - 1), where Q[i] is the set of all neighbours of i with smaller numbers, and a drawing on one page in which
    the vertex i is on the position place[i]. For every i the program checks that any two vertices of Q[i] are adjacent and that the general bound for the number of crossings
    with the largest end i holds. It returns the list of the pairs (number of crossings with the largest end i, list of the numbers N_j)."""
    n, result = len(Q) - 1, [None]
    G = [(h, i) for i in range(1, n + 1) for h in Q[i]]
    last = [0] * (n + 1)
    for (f, u), (g, v) in itertools.combinations([(tuple(sorted((place[h], place[i]))), (h, i)) for h, i in G], 2):
        if crosses(f, g):
            last[max(u + v)] += 1
    for i in range(1, n + 1):
        assert all(a in Q[b] for a, b in itertools.combinations(sorted(Q[i]), 2))
        common = [sum(h in Q[v] or v in Q[h] for h in Q[i]) for v in range(1, i) if v not in Q[i]]
        N = [None] + [sum(m >= j for m in common) for j in range(1, len(Q[i]) + 1)]
        assert last[i] >= comb(len(Q[i]), 3) + sum((j - 1) // 2 * N[j] for j in range(1, len(N)))
        result.append((last[i], N))
    return result


def interval_graphs():
    """Theorem 6(b) and the steps of its proof"""
    for M, w in [(5, 1), (7, 2), (9, 4)]:                        # ladders are interval graphs
        rung = [min(a, 2 * M + 1 - a) for a in range(1, 2 * M + 1)]
        assert ladder(M, w) == {(a, b) for a, b in itertools.combinations(range(1, 2 * M + 1), 2) if max(rung[a - 1], rung[b - 1]) <= min(rung[a - 1], rung[b - 1]) + w}
    for _ in range(300):
        n = random.randint(3, 15)
        left = sorted(random.randint(0, 30) for _ in range(n))
        right = [x + random.randint(0, random.choice([3, 8, 20, 40])) for x in left]
        Q = [set()] + [{h + 1 for h in range(i) if right[h] >= left[i]} for i in range(n)]
        d, e, total = [len(q) for q in Q], sum(len(q) for q in Q), 0
        for i, x in enumerate(largest_end(Q, [None] + random.sample(range(n), n))):
            if x:                                                # Step 1
                assert all(x[1][d[i] + 1 - s] >= d[i - s] - (d[i] - s) for s in range(1, d[i] + 1))
                assert 2 * x[0] >= sum(d[i - s] * plus(d[i] - 1 - s) for s in range(1, d[i] + 1))
                total += x[0]
        interval_steps(d[1:])
        assert 4 * n * n * total >= e ** 3 - 12 * n * e * e
    for _ in range(1500):                                        # Steps 2 and 3 for longer sequences
        d, top, q = [0], random.choice([3, 6, 12, 25]), random.random()
        while len(d) < 60:
            d.append(min(d[-1] + 1, top) if random.random() < q else random.randint(0, d[-1] + 1))
        interval_steps(d[:random.randint(1, 60)])
    print("Theorem 6(b): 300 random drawings of interval graphs and 1500 sequences, all steps of the proof hold")


def chordal_graph(n, d, kind):
    """a d-connected chordal graph with the vertices 1, ..., n: every vertex i has at least min(i - 1, d) neighbours before it, and they are pairwise adjacent; the sets of these neighbours"""
    Q = [set()] + [set(range(1, i)) for i in range(1, min(n, d + 1) + 1)]
    while len(Q) <= n:
        i = len(Q)
        if kind == "path":                                       # the d-th power of a path
            Q.append(set(range(i - d, i)))
        elif kind == "star":                                     # all vertices are joined to the first complete graph
            Q.append(set(range(1, d + 1)))
        else:                                                    # d vertices of a complete graph (then the graph is a d-tree) or more
            v = random.randint(d + 1 if kind == "random" else max(d + 1, i - 3), i - 1)
            size = d if kind != "more" or random.random() < 0.5 else random.randint(d, len(Q[v]) + 1)
            Q.append(set(random.sample(sorted(Q[v] | {v}), size)))
    return Q


def chordal_graphs():
    """Theorem 6(c) and the steps of its proof"""
    def factor(d):
        return comb(d, 3) + sum((j - 1) // 2 * (d + 1 - j) for j in range(1, d + 1))

    def best(d, i):                                              # crossings with the largest end i in the drawing of the d-th power of a path
        return comb(min(i - 1, d), 3) + sum((j - 1) // 2 * min(d + 1 - j, plus(i - 1 - d)) for j in range(1, d + 1))

    for d in range(1, 60):
        assert 2 * factor(d) == 2 * comb(d, 3) + comb(d + 1, 3) - d * d // 4 and 8 * factor(d) == d * (d - 2) * (2 * d - 1) + d % 2
        assert all(best(d, i) <= factor(d) and (i < 2 * d or best(d, i) == factor(d)) for i in range(1, 3 * d))
    for _ in range(500):
        d = random.randint(1, 7)
        n = random.randint(d + 1, 18)
        total, Q = 0, chordal_graph(n, d, random.choice(["path", "star", "near", "random", "more", "more"]))
        for i, x in enumerate(largest_end(Q, [None] + random.sample(range(n), n))):
            if x:
                R = set(random.sample(sorted(Q[i]), min(i - 1, d)))                        # d elements of Q_i
                common = [sum(h in Q[v] or v in Q[h] for h in R) for v in range(1, i) if v not in R]
                N = [None] + [sum(m >= j for m in common) for j in range(1, len(R) + 1)]
                assert all(N[j] >= min(d + 1 - j, i - 1 - d) for j in range(1, len(N)))
                assert x[0] >= comb(len(R), 3) + sum((j - 1) // 2 * N[j] for j in range(1, len(N))) >= best(d, i)
                total += x[0]
        assert total >= sum(best(d, i) for i in range(1, n + 1)) >= factor(d) * (n - 2 * d)
    for d in range(1, 9):                                        # the drawing of the d-th power of a path
        n = 3 * d + 4
        order = list(range(1, n + 1, 2)) + list(range(n - n % 2, 0, -2))
        for i, x in enumerate(largest_end(chordal_graph(n, d, "path"), [None] + [order.index(i) for i in range(1, n + 1)])):
            assert not x or x[0] == best(d, i)
    for d, n in [(3, 5), (3, 6), (4, 6), (4, 7)]:                # all d-connected chordal graphs with n vertices and all drawings
        graphs = {frozenset(itertools.combinations(range(1, d + 2), 2))}
        for i in range(d + 2, n + 1):
            graphs = {G | {(h, i) for h in q} for G in graphs for size in range(d, i) for q in itertools.combinations(range(1, i), size) if all(f in G for f in itertools.combinations(q, 2))}
        least = min(crossings_fast({(min(o[a - 1], o[b - 1]), max(o[a - 1], o[b - 1])) for a, b in G}, n) for G in graphs for o in ((1,) + o for o in itertools.permutations(range(2, n + 1))))
        assert least == sum(best(d, i) for i in range(1, n + 1))
    for _ in range(300):                                         # chordal graphs in the sense of the definition: no cycle without a chord, and a set that separates the graph has at least d elements
        d = random.randint(1, 4)
        n = random.randint(d + 1, 8)
        Q = chordal_graph(n, d, "more")
        adjacent = [[a in Q[b] or b in Q[a] for a in range(n + 1)] for b in range(n + 1)]
        for size in range(4, n + 1):
            for c in itertools.combinations(range(1, n + 1), size):
                assert any(sum(adjacent[a][b] for b in c) != 2 for a in c) or not connected(c, adjacent)
        assert all(connected([v for v in range(1, n + 1) if v not in S], adjacent) for size in range(d) for S in itertools.combinations(range(1, n + 1), size))
    print("Theorem 6(c): 500 random drawings of d-connected chordal graphs, the powers of a path with d <= 8, and all drawings of all these graphs for d = 3, n <= 6 and d = 4, n <= 7, no error")


def steep():
    """Section 5.6 and Theorem 3(b)"""
    def T(v):
        return v * (v + 1) // 2 if v > 0 else 0

    def choice(s, h, t=3):                                       # the numbers r_j, w_j and L, and the function g; steps of t as in the remark
        r = [None] + [h + t * (s - j) if j <= s else h + s - j for j in range(1, s + h)] + [0] * 60
        w = [None] + [(h + t * s) * (j - 1) - T(j - 1) for j in range(1, s + 1)]
        L = w[s] + T(h)
        w += [L - T(v) for v in r[s + 1:]]
        assert L - T(r[s]) == w[s] and all(v <= L for v in w[1:])
        return r, w, L, lambda x: (t - 1) * (s - x) * (s - x - 1) // 2 if x <= s else 0

    def cost(r, g, j, x, edge):
        return T(r[j] - x) + (sum(plus(v - x) for v in r[1:j]) + g(x) if edge else 0)

    for s, t in [(s, 3) for s in range(1, 6)] + [(s, t) for s in range(1, 4) for t in (1, 2, 4, 5)]:
        for h in range(s, 3 * s + 3):
            r, w, L, g = choice(s, h, t)
            assert t != 3 or all(w[j] == sum(min(j - 1, i) for i in range(h + s)) + 2 * s * min(j - 1, s - 1) for j in range(1, h + s + 5))
            for j in range(1, s + h + 3):                        # (32)
                for x, y in itertools.combinations_with_replacement(range(r[1] + 3), 2):
                    assert x * y + cost(r, g, j, x, False) + cost(r, g, j, y, False) >= T(r[j])
                    assert x * y + cost(r, g, j, x, True) + cost(r, g, j, y, True) >= T(r[j]) + w[j]
            for _ in range(20):                                  # (31)
                l, q = random.randint(1, 40), random.random()
                near = {j for j in range(1, l + 1) if random.random() < q}
                assert sum(cost(r, g, j, sum(i > j for i in near), j in near) for j in range(1, l + 1)) == sum(map(T, r[1:l + 1])) + sum(map(g, range(len(near))))
    for s in range(1, 40):                                       # (34), and the choice t = 4, h = 3s in the remark
        r, w, L, g = choice(s, 3 * s, 4)
        assert L == 11 * s * s - 5 * s
        assert 2 * (sum(L - v for v in w[1:]) + 2 * sum(map(T, r[1:])) + 4 * sum(map(g, range(s)))) == 99 * s ** 3 - 33 * s * s - 6 * s
        r, w, L, g = choice(s, 2 * s)
        sums = [sum(L - v for v in w[1:]), sum(map(T, r[1:])), sum(map(g, range(s)))]
        assert 2 * L == 13 * s * s - 7 * s
        assert [2 * sums[0], 6 * sums[1], 3 * sums[2]] == [11 * s ** 3 - 2 * s * s - s, 47 * s ** 3 - 21 * s * s - 2 * s, s ** 3 - s]
        assert 2 * (sums[0] + 2 * sums[1] + 4 * sums[2]) == 45 * s ** 3 - 16 * s * s - 5 * s

    def f(s, z):
        return Fraction((13 * s * s - 7 * s) * z - (45 * s ** 3 - 16 * s * s - 5 * s), 2) - Fraction(2, 25) * z ** 3 + z * z / 2

    assert f(1, Fraction(25, 4)) == Fraction(27, 4) and f(1, Fraction(41, 5)) > 2
    for s in range(2, 500):
        ends = [321 * s ** 3 + 20607 * s * s - 45502 * s + 20449, 321 * s ** 3 + 20945 * s * s - 22700 * s + 14625]
        assert [f(s, Fraction(26 * s - 11, 5)), f(s, Fraction(26 * s + 15, 5))] == [Fraction(v, 6250) for v in ends] and min(ends) > 0
    for run in range(1500):                                      # (30) for random graphs and ladders, (33) and Theorem 3(b) for their drawings on k pages
        k = random.randint(1, 4)
        if run % 3:
            n, q = random.randint(3, 24), random.random()
            pages = [set() for _ in range(k)]
            for a, b in itertools.combinations(range(1, n + 1), 2):
                if random.random() < q:
                    pages[random.randrange(k) if run % 3 == 1 else (a + b) * k // (2 * n + 1)].add((a, b))
        else:
            n, S = random.randint(10, 40), random.randint(1, 4)
            pages = [{f for f in page if 1 <= f[0] < f[1] <= n} for page in book(n, k, S, n - random.randint(0, 2 * S))]
        s = random.randint(1, 4)
        r, w, L, g = choice(s, random.randint(s, 3 * s + 2), random.choice((3, 3, 3, 1, 2, 4, 5)))
        cr, loss = [crossings_fast(page, n) for page in pages], sum(map(T, r[1:])) + 2 * sum(map(g, range(s)))
        for page, v in zip(pages, cr):
            assert v >= sum(w[b - a] for a, b in page) - n * loss
        e = sum(map(len, pages))
        assert sum(cr) >= L * e - n * (sum(L - v for v in w[1:]) + k * loss)
        assert k != 2 or 100 * n * n * sum(cr) >= 8 * e ** 3 - 50 * n * e * e
    for p, q, value in ((Fraction(13, 2), Fraction(45, 2), Fraction(4394, 54675)), (11, Fraction(99, 2), Fraction(176, 2187))):
        assert 4 * Fraction(p) ** 3 / (27 * Fraction(q) ** 2) == value     # the largest value of p s^2 z - q s^3 is 4p^3/(27q^2) z^3
    for k in range(1, 200):                                      # the remark at the end of the section
        p, q = k * k + 4 * k + 8, k ** 4 + 7 * k ** 3 + 24 * k * k + 38 * k + 14
        assert Fraction(2 * p ** 3, 3 * q * q) > Fraction(2, 3 * (k + 1) ** 2)
        s = 1000
        r, w, L, g = choice(s, (k + 1) * s) if k < 4 else (None,) * 4
        if r:
            D = sum(L - v for v in w[1:]) + k * (sum(map(T, r[1:])) + 2 * sum(map(g, range(s))))
            assert abs(2 * L / s ** 2 / p - 1) < 0.01 and abs(6 * D / s ** 3 / q - 1) < 0.01
    print("Section 5.6: all steps for s <= 5 and h <= 3s + 2, 1500 drawings on up to four pages, no error; Theorem 3(b): the intervals in the proof for s < 500")


def connected(c, adjacent):
    """is the subgraph with the vertices c connected?"""
    c = list(c)
    reached, todo = {c[0]}, [c[0]]
    while todo:
        a = todo.pop()
        for b in c:
            if adjacent[a][b] and b not in reached:
                reached.add(b)
                todo.append(b)
    return len(reached) == len(c)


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

    for d in range(8):                                           # the two inequalities for T(x, y) in Section 5.3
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
    chordal_graphs()
    steep()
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

    constants = []                                               # Theorem 5
    for M, N, _, _ in TABLE:
        L, D, s, mu, _ = numbers(M, N)
        constants.append((L, mu))
        if M < 100:
            assert check_lemma_13({(i, k) for i in range(N) for k in range(N) if in_B(i, k, M, N)}, M, (1, 2)) == (L, D, s, mu)
    assert 400 * constants[-1][0] ** 3 >= 24 * 27 * constants[-1][1] ** 2 and all(difference(*x, z - 1) > 0 for x, row in zip(constants, TABLE) for z in row[2:] if z)
    for _ in range(40):
        M, size = random.randint(1, 9), random.randint(1, 5)
        B = {(i, k) for i in range(size) for k in range(i + 1) if random.random() < 0.6}
        B |= {(k, i) for i, k in B}
        L, _, _, mu = check_lemma_13({(i, k) for i, k in B if i <= M}, M, (1, 2, 3))
        constants.append((L, mu))
    print(f"Lemma 13, the function Psi for the first set in Table 4 and for 40 random sets: no error; constant in Theorem 5: {4 * constants[4][0] ** 3 / (27 * constants[4][1] ** 2):.5f}")
    for run in range(600):
        n = random.randint(2, 60)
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
        assert c >= max(L * t * t * (e - n) - mu * t ** 3 * n for L, mu in constants for t in range(12)) and 100 * n * n * c + 200 * n * e * e >= 24 * e ** 3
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

    values = {2: [18, 36, 60, 100, 150, 225, 315, 441, 588, 784, 1008, 1296, 1620],                                          # Table 1, n = 8, ..., 20
              3: [5, 9, 20, 34, 51, 83, 121, 165, 235, 315, 405, 535, 680],
              4: [0, 3, 7, 12, 18, 34, 53, 75, 100, 146, 198, 256, 320],
              5: [0, 0, 0, 4, 9, 15, 22, 30, 51, 75, 102, 132, 165],
              6: [0, 0, 0, 0, 0, 5, 11, 18, 26, 35, 45, 71, 100]}
    for k, row in values.items():
        assert row == [Z(k, n) for n in range(8, 21)]
    rows = [(20, 53, 21, 75), (148, 1259, 160, 1431), (766, 15817, 826, 16703), (2935, 121696, 3122, 125005), (15003, 1426241, 16234, 1443706)]
    assert rows == [numbers(M, N)[:4] for M, N, _, _ in TABLE]   # Table 4: L, D, s and mu
    print("Tables 1 and 4: no error")

    count = 0
    while count < 1000:                                          # Theorem 3(a)
        n, k, q = random.randint(5, 14), random.randint(1, 3), random.random()
        pages = [set() for _ in range(k)]
        for f in itertools.combinations(range(1, n + 1), 2):
            if random.random() < q:
                random.choice(pages).add(f)
        e, M = sum(map(len, pages)), (k + 1) * n
        if e >= M:
            assert sum(crossings(G, n) for G in pages) * 3 * M * M >= e * (e - M) * (2 * e - M)
            count += 1
    print(f"Theorem 3(a), random drawings: {count} drawings, no error")
    print(f"all checks passed ({time.time() - start:.0f} seconds)")


if __name__ == "__main__":
    main()
