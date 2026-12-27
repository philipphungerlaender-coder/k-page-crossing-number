"""Independent checks for Section 7 of the paper "The k-page crossing number of the complete graph".

Python standard library only, all computations in exact integers. Run:  python3 check_optimal.py
The program does not use the Lean proof. The vertices are 0..n-1 on a circle. The sides of the n-gon are left out, because they never cross.
"""
import itertools
import random
import time
from collections import Counter
from math import comb


def Z(k, n):
    m, s = divmod(n, k)
    f = lambda r: r * (r - 1) * (r - 2) * (2 * n - 3 - r)
    return (s * f(m + 1) + (k - s) * f(m)) // 24


def diagonals(n):
    return [(a, b) for a in range(n) for b in range(a + 2, n) if b - a != n - 1]


def crosses(f, g):
    (a, c), (b, d) = min(f, g), max(f, g)
    return a < b < c < d


def level(f, n, i):
    l = f[1] - f[0] - 1
    return min(l, n - 2 - l, i)


def weight(f, n, m):
    return sum(level(f, n, i) for i in range(m))


def constant(n, m):
    return -n * comb(m + 1, 3) + 3 * comb(m + 2, 4)


def as_set(D, G):
    return {f for i, f in enumerate(D) if G >> i & 1}


def is_block(G, n, r):
    """do the diagonals in G form exactly r consecutive classes?"""
    return any(G == {f for f in diagonals(n) if (sum(f) + t) % n < r} for t in range(n))


def all_graphs(n, ms):
    """for every m in ms the list of all graphs (as bit masks) with equality in Theorem 2; all graphs are visited in the order of a Gray code"""
    D = diagonals(n)
    cross = [sum(1 << j for j, g in enumerate(D) if crosses(f, g)) for f in D]
    w = {m: [weight(f, n, m) for f in D] for m in ms}
    c = {m: constant(n, m) for m in ms}
    equal = {m: [] for m in ms}
    G = cr = 0
    s = dict.fromkeys(ms, 0)
    for step in range(1, (1 << len(D)) + 1):
        for m in ms:
            slack = cr - s[m] - c[m]
            assert slack >= 0                                                                      # Theorem 2
            if slack == 0:
                equal[m].append(G)
        i = (step & -step).bit_length() - 1
        if i == len(D):
            break
        sign = -1 if G >> i & 1 else 1
        if sign == 1:
            cr += bin(cross[i] & G).count("1")
        G ^= 1 << i
        if sign == -1:
            cr -= bin(cross[i] & G).count("1")
        for m in ms:
            s[m] += sign * w[m][i]
    return D, equal


def equality_graphs(n, m):
    """the same list as in all_graphs, but much faster: there is equality in Theorem 2 if and only if there is equality in Lemma 10 for all pairs a < b on the levels that are used in the proof.
    We add the vertices from left to right. For every vertex a we keep the possible numbers of neighbours of a that are still to come."""
    H = (n - 2) // 2
    possible = {}
    for b in range(n):
        for a in range(b):
            l, before, after = b - a - 1, a, n - 1 - b
            for e in (0, 1):                                                                       # e = 1 if ab is an edge
                z, zc = (0, l) if e else (l, 0)
                for y in range(before + 1):
                    possible[a, b, e, y] = sum(
                        1 << x for x in range(after + 1)
                        if (x == after or y == before or x + y + z >= m - 1)                       # (b) for G and i < m
                        and (x == 0 or y == 0 or after - x + before - y + zc >= H)                 # (b) for the complement and i <= H
                        and (x == 0 or y == 0 or all(z >= i or x + y + z <= i for i in range(m, H + 1))))   # (a) for G and i >= m
    D = diagonals(n)
    bit = {f: 1 << i for i, f in enumerate(D)}
    found = []

    def add_vertex(b, rest, G):
        if b == n:
            found.append(G)
            return
        full = (1 << (n - b)) - 1
        new = [0] * b + [full]

        def choose(a, y, G):
            if a == b:
                add_vertex(b + 1, new[:], G)
                return
            side = b - a in (1, n - 1)
            for e in ((1,) if side else (0, 1)):
                r = rest[a] >> e & possible[a, b, e, y] & full
                if r:
                    new[a] = r
                    choose(a + 1, y + e, G | (bit[a, b] if e and not side else 0))
        choose(0, 0, G)
    add_vertex(0, [], 0)
    return D, found


def neighbours(G, n):
    N = [set() for _ in range(n)]
    for a, b in G:
        N[a].add(b)
        N[b].add(a)
    return N


def three_lemmas(G, n, M):
    """Lemmas 17, 18 and 19 for all pairs of vertices, and the numbers of neighbours of the vertices"""
    N = neighbours(G, n)
    for a in range(n):
        for d in range(1, n):                                                                      # Lemma 17 for all ways to divide the arc from b to a
            b = (a + d) % n
            z = 0 if b in N[a] else d - 1
            arc = [(b + j) % n for j in range(1, n - d)]
            for cut in range(len(arc) + 1):
                x, y = sum(v in N[a] for v in arc[:cut]), sum(v in N[b] for v in arc[cut:])
                assert not (x and y) or x + y + z <= M
                assert not (x < cut and y < len(arc) - cut) or x + y + z >= M - 1
        assert len(N[a]) <= M - 1 if (a + 1) % n in N[a - 1] else len(N[a]) >= M - 1
        row = [l for l in range(2, n - 1) if (a + l) % n in N[a]]                                  # the neighbours of a
        assert all(h == g + 1 or g == 2 or h == n - 2 or g - 1 + n - h - 1 <= M - 1 for g, h in zip(row, row[1:]))   # Lemma 18
        assert all((a + l) % n in N[a - 1] or (a + l + 1) % n in N[a] for l in row if 3 <= l <= n - 3)   # Lemma 19


def optimal_drawings(D, equal, k):
    """all partitions of the diagonals into k graphs with equality in Theorem 2"""
    table, by_first = set(equal), {}
    for G in equal:
        by_first.setdefault(G & -G, []).append(G)
    found = set()

    def extend(rest, pages):
        if len(pages) == k - 1:
            if rest in table:
                found.add(tuple(sorted(pages + [rest])))
            return
        for G in by_first.get(rest & -rest, []):
            if G & ~rest == 0:
                extend(rest & ~G, pages + [G])
    extend((1 << len(D)) - 1, [])
    return found


def number_of_classes(D, drawings, n):
    """number of drawings up to rotations, reflections and permutations of the pages"""
    index = {f: i for i, f in enumerate(D)}
    maps = [[1 << index[tuple(sorted(((s * a + r) % n, (s * b + r) % n)))] for a, b in D] for r in range(n) for s in (1, -1)]

    def image(G, p):
        H = 0
        while G:
            H |= p[(G & -G).bit_length() - 1]
            G &= G - 1
        return H
    seen, count = set(), 0
    for d in drawings:
        if d not in seen:
            count += 1
            seen.update(tuple(sorted(image(G, p) for G in d)) for p in maps)
    return count


def standard(n, k):
    """page of every class in the standard drawing"""
    m, s = divmod(n, k)
    return [p for p in range(k) for _ in range(m + (p < s))]


def total_crossings(page):
    """number of crossings of a drawing, given as a dictionary {diagonal: page}"""
    return sum(page[f] == page[g] and crosses(f, g) for f, g in itertools.combinations(page, 2))


def one_page():
    """Theorem 16(a), one page at a time"""
    for n, m in [(7, 2), (8, 2)]:
        D, equal = all_graphs(n, [m, m + 1])
        for i in (m, m + 1):
            if i <= (n - 1) // 2:
                assert set(equal[i]) == set(equality_graphs(n, i)[1])
        both = set(equal[m]) & set(equal[m + 1])
        assert len(both) == n and all(is_block(as_set(D, G), n, m + 1) for G in both)
        print(f"n = {n}, m = {m}: among all {2 ** len(D)} graphs, exactly the {n} graphs with {m + 1} consecutive classes have equality in Theorem 2 for m and for m + 1")
    cases = [(n, m) for n in range(9, 14) for m in range(2, (n - 1) // 2) if (n, m) not in ((12, 2), (13, 2))]
    for n, m in cases:
        D, G1 = equality_graphs(n, m)
        both = set(G1) & set(equality_graphs(n, m + 1)[1])
        assert len(both) == n and all(is_block(as_set(D, G), n, m + 1) for G in both)
    print("the same for (n, m) =", ", ".join(map(str, cases)))
    for n in range(6, 15, 2):
        m = n // 2 - 1
        D, G1 = equality_graphs(n, m)
        full, table = (1 << len(D)) - 1, set(G1)
        both = [G for G in G1 if full ^ G in table]
        assert len(both) == n and all(is_block(as_set(D, G), n, m + 1) for G in both)
    print("two pages and even n <= 14: equality on both pages only if each page consists of n / 2 consecutive classes")
    count = 0
    for n in range(7, 14):
        for M in range(3, (n - 1) // 2 + 1):
            D, G1 = equality_graphs(n, M)
            for G in random.sample(G1, min(len(G1), 2000)):
                three_lemmas(as_set(D, G), n, M)
                count += 1
    print(f"Lemmas 17, 18 and 19 hold for graphs with equality in Theorem 2 for n <= 13 and M >= 3 ({count} graphs, all of them for n <= 11)")


def subsets_two_pages(m):
    """the sets of diagonals of the classes 0 and m + 1 in the theorem on two pages: bit l - 1 of A (or B) stands for the diagonal in class 0 (or m + 1) with l vertices on its shorter side"""
    for A in range(1 << (m - 1)):
        for B in range(1 << (m - 1)):
            if A == 0 or B == 0 or A.bit_length() + B.bit_length() < m:
                yield A, B


def two_page_drawings(n):
    """all drawings that are described in the theorem on two pages, for fixed vertices, as pairs of bit masks"""
    m, D = n // 2, diagonals(n)
    bit = {f: 1 << i for i, f in enumerate(D)}
    full, found = (1 << len(D)) - 1, set()
    for t in range(n):                                                                             # the class of ab is a + b - t
        first, last = [sorted((f for f in D if (sum(f) - t) % n == c), key=lambda f: level(f, n, n)) for c in (0, m + 1)]
        complete = sum(bit[f] for f in D if 1 <= (sum(f) - t) % n <= m)
        short = {(2 * v - t) % n: bit[tuple(sorted(((v - 1) % n, (v + 1) % n)))] for v in range(n)}   # the diagonals {v - 1, v + 1}
        for A, B in subsets_two_pages(m):
            G = complete | sum(bit[f] for i, f in enumerate(first) if A >> i & 1) | sum(bit[f] for i, f in enumerate(last) if B >> i & 1)
            found.add(tuple(sorted((G, full ^ G))))
            for r in range(2, m):                                                                  # the possible exception
                if A >> (r - 2) & 1 and B >> (m - r - 1) & 1:
                    found.add(tuple(sorted((G ^ short[r], full ^ G ^ short[r]))))
    return found


def numberings(n, k, condition=True):
    """all numberings of the diagonals, up to adding a constant, with the property in part (a) of the theorem on three and more pages (or all numberings, if condition is False).
    Every diagonal is written as (a, b) with 0 <= a + b < n; the result is a list of dictionaries {(a, b): number}. All conditions are bounds for differences of two numbers.
    We first compute the best bounds that follow from them. Then every choice of numbers for the first diagonals within these bounds can be completed."""
    m, big = (n - 1) // k, 10 ** 6
    cells = [((c - l) // 2, (c + l) // 2) for c in range(n) for l in range(2, n - 1) if (c + l) % 2 == 0]
    N = len(cells)
    top = [[0 if i == j else big for j in range(N)] for i in range(N)]                             # P(cell j) - P(cell i) <= top[i][j]
    for i, (a, b) in enumerate(cells):
        for j, (c, d) in enumerate(cells):
            for (s, t), r in (((a, b), 0), ((b, a + n), k)):                                       # the number of (s, t) is P(cell i) + r
                if s <= c and t <= d:
                    top[j][i] = min(top[j][i], -r)
                if c <= s and d <= t:
                    top[i][j] = min(top[i][j], r)
                if condition and s < c < t < d < s + n:
                    if c + d - s - t <= m:
                        top[i][j] = min(top[i][j], r + 1)
                    else:
                        top[j][i] = min(top[j][i], -r - 1)
                if condition and c < s < d < t < c + n:
                    if s + t - c - d <= m:
                        top[j][i] = min(top[j][i], 1 - r)
                    else:
                        top[i][j] = min(top[i][j], r - 1)
    for h in range(N):
        for row in top:
            if row[h] < big:
                x = row[h]
                for j, y in enumerate(top[h]):
                    if x + y < row[j]:
                        row[j] = x + y
    P, found = [0] * N, []

    def choose(j):
        if j == N:
            found.append(dict(zip(cells, P)))
            return
        for p in range(max(P[i] - top[j][i] for i in range(j)), min(P[i] + top[i][j] for i in range(j)) + 1):
            P[j] = p
            choose(j + 1)
    choose(1)
    return found


def number(P, n, k, a, b):
    """the number of the pair (a, b) for all integers a and b with a + 2 <= b <= a + n - 2"""
    r = 0
    while a + b >= n:
        a, b, r = b - n, a, r + k                                                                  # (b, a + n) has the number of (a, b) plus k
    while a + b < 0:
        a, b, r = b, a + n, r - k
    return P[a, b] + r


def pages_of(P, n, k):
    """the drawing that belongs to a numbering, as a sorted tuple of bit masks"""
    G = [0] * k
    for i, (a, b) in enumerate(diagonals(n)):
        G[number(P, n, k, a, b) % k] |= 1 << i
    return tuple(sorted(G))


def moves(n, k, drawings):
    """all drawings that arise from the given ones if we move diagonals {v - 1, v + 1}, one after the other, to pages with the same number of diagonals at v"""
    D = diagonals(n)
    bit = {f: 1 << i for i, f in enumerate(D)}
    star = [sum(bit[f] for f in D if v in f) for v in range(n)]
    short = [bit[tuple(sorted(((v - 1) % n, (v + 1) % n)))] for v in range(n)]
    found, todo = set(drawings), list(drawings)
    while todo:
        d = todo.pop()
        for v in range(n):
            p = next(i for i, G in enumerate(d) if G & short[v])
            for q in range(k):
                if q != p and bin(d[p] & star[v]).count("1") == bin(d[q] & star[v]).count("1"):
                    e = list(d)
                    e[p] ^= short[v]
                    e[q] ^= short[v]
                    e = tuple(sorted(e))
                    if e not in found:
                        found.add(e)
                        todo.append(e)
    return found


def three_classes(n):
    """the drawings in part (c) of the theorem on three and more pages, for fixed vertices, as sorted tuples of bit masks: three chosen classes, and intervals of m or m - 1 classes between them"""
    m, D = (n - 1) // 3, diagonals(n)
    widths = [m] * (n - 3 * m) + [m - 1] * (3 * m + 3 - n)                                         # the intervals contain n - 3 = 3 (m - 1) + (n - 3 m) classes
    cuts = [0, widths[0] + 1, widths[0] + widths[1] + 2, n]
    bit = {f: 1 << i for i, f in enumerate(D)}
    subsets = lambda C: [set(S) for r in range(len(C) + 1) for S in itertools.combinations(C, r)]
    found = set()
    for t in range(n):                                                                             # the class of ab is a + b - t
        chosen = [[f for f in D if (sum(f) - t) % n == c] for c in cuts[:3]]
        inner = [sum(bit[f] for f in D if a < (sum(f) - t) % n < b) for a, b in zip(cuts, cuts[1:])]
        pairs = [[(f, g) for f in chosen[p] for g in chosen[(p + 1) % 3] if crosses(f, g)] for p in range(3)]
        # X in choices[p]: these diagonals of the class before the page p lie on this page, the others on the page before it
        fits = lambda p, X, Y: all(not (f in X and g not in Y) for f, g in pairs[p]) if widths[p] == m else all(f in X or g not in Y for f, g in pairs[p])
        choices = [subsets(C) for C in chosen]
        for X, Y in itertools.product(choices[0], choices[1]):
            if fits(0, X, Y):
                for W in choices[2]:
                    if fits(1, Y, W) and fits(2, W, X):
                        pages = list(inner)
                        for p, S in enumerate((X, Y, W)):
                            for f in chosen[p]:
                                pages[p if f in S else p - 1] |= bit[f]
                        found.add(tuple(sorted(pages)))
    return found


def number_three_pages(n):
    """the number of drawings on three pages for fixed vertices, by the theorem"""
    m = (n - 1) // 3
    a = 3 * 2 ** ((n - 1) // 2) if n % 2 else 17 * 2 ** ((n - 6) // 2)
    return n * (a - (2 * m + 13 if n % 3 == 1 else 5 * m + 17) * 2 ** m // 4)


def three_sets(n, c):
    """the triples (X, Y, W) in the proof of the theorem on the number of drawings on three pages, as sets of lengths"""
    m, s = (n - 1) // 3, n - 3 * ((n - 1) // 3)
    d = m + s - 1                                                                                  # delta
    lengths, others = [range(2 + e % 2, n - 1, 2) for e in (c, c + d)]                             # the lengths in class c and in the classes c - d and c + d
    meet = lambda x, y, d: abs(x - y) < d < x + y < 2 * n - d
    subsets = lambda C: [frozenset(S) for r in range(len(C) + 1) for S in itertools.combinations(C, r)]
    for Y in subsets(others)[1:]:
        for W in subsets(others):
            if not any(meet(y, w, 2 * d) for y in Y for w in W):
                no, yes = [{x for x in lengths if any(meet(x, y, d) for y in S)} for S in (Y, W)]
                if not no & yes:
                    for S in subsets([x for x in lengths if x not in no | yes]):
                        yield S | yes, Y, W


def three_page_drawings(n):
    """all optimal drawings on three pages for n >= 10, where 3 does not divide n, as in the proof of the theorem on their number, for fixed vertices"""
    m, s = (n - 1) // 3, n - 3 * ((n - 1) // 3)
    d, D = m + s - 1, diagonals(n)
    bit, found, others = {f: 1 << i for i, f in enumerate(D)}, [], []
    A, B, C = range(3)
    for c0 in range(n):
        for X, Y, W in three_sets(n, c0):
            page = {}
            for e in range(c0 - d, c0 - d + n):
                for l in range(2 + e % 2, n - 1, 2):
                    if e == c0 - d:
                        p = (C if l in W else A) if s == 1 else (A if l in Y else C)
                    elif e == c0 + d:
                        p = (C if l in Y else B) if s == 1 else (B if l in W else C)
                    else:
                        p = A if e < c0 or (e == c0 and l in X) else B if e < c0 + d else C
                    page[tuple(sorted(((e - l) // 2 % n, (e + l) // 2 % n)))] = p
            assert len(page) == len(D)
            found.append(tuple(sorted(sum(bit[f] for f in D if page[f] == p) for p in range(3))))
            on = lambda a, b: page[tuple(sorted((a % n, b % n)))]
            degree = lambda v: Counter(on(v, v + l) for l in range(2, n - 1))
            for v in range(n):
                # can we move {v - 1, v + 1} to the page H of none of the two next longer diagonals?
                deg, Q = degree(v), on(v - 1, v + 1)
                possible = [H for H in range(3) if H != Q and H not in (on(v - 2, v + 1), on(v - 1, v + 2)) and deg[H] == deg[Q]]
                # the integer c with 2 v = c + m + y and 0 <= y < n; for c = c0 + n the lengths l become n - l
                y = (2 * v - c0 - m) % (2 * n)
                y, X1, Y1, W1 = (y, X, Y, W) if y < n else (y - n, *({n - l for l in S} for S in (X, Y, W)))
                good = s == 1 and 2 <= y <= m + 1 and y in Y1 and (2 * m + y in W1 if y <= m - 1 else m + y in X1)
                assert possible == ([B if m + y in X1 else A] if good else [])
                if not good:
                    continue
                H = possible[0]
                assert sorted(deg.values()) == [m - 1, m - 1, m] and max(Y1) == y
                assert min(W1) == 2 * m + y if y <= m - 1 else not W1 and min(X1) == m + y
                others.append((v, y, tuple(sorted(sum(bit[f] for f in D if (H if f == tuple(sorted(((v - 1) % n, (v + 1) % n))) else page[f]) == p) for p in range(3)))))
                f = tuple(sorted(((v - 1) % n, (v + 1) % n)))
                page[f] = H
                for w in (v - 1, v + 1):                                                           # then {w - 1, w + 1} cannot be moved
                    e = degree(w)
                    assert any(e[p] <= m - 2 for p in range(3) if p != H)
                page[f] = Q
    assert len(found) == len(set(found)) == number_three_pages(n) - (n * m * 2 ** (m - 2) if s == 1 else 0)
    assert n > 14 or set(found) == three_classes(n)
    assert Counter((v, y) for v, y, _ in others) == {(v, y): 2 ** (m - 2) for v in range(n) for y in range(2, m + 2) if s == 1}
    result = set(found) | {G for _, _, G in others}
    assert len(result) == len(found) + len(others) == number_three_pages(n)
    return result


def count_drawings():
    """all optimal drawings for small n and k, up to rotations, reflections and permutations of the pages"""
    expected = {2: {5: 1, 6: 1, 7: 4, 8: 1, 9: 9, 10: 1, 11: 25, 12: 1, 13: 58},
                3: {7: 4, 8: 5, 9: 1, 10: 18, 11: 17, 12: 1, 13: 55, 14: 69},
                4: {9: 51}}
    for k, numbers in expected.items():
        for n, number in numbers.items():
            D, equal = equality_graphs(n, (n - 1) // k)
            drawings = optimal_drawings(D, equal, k)
            for d in random.sample(sorted(drawings), min(5, len(drawings))):
                assert total_crossings({f: p for p, G in enumerate(d) for f in as_set(D, G)}) == Z(k, n)
            assert number_of_classes(D, drawings, n) == number
            assert (number == 1) == (n % k == 0 or (n, k) == (5, 2))
            if k == 2 and n % 2 == 1:
                assert drawings == two_page_drawings(n)                                            # the theorem on two pages, part (a)
            if n > 2 * k:
                all_moves = moves(n, k, {pages_of(P, n, k) for P in numberings(n, k)})             # the theorem on three and more pages, parts (a) and (b)
                assert all_moves <= drawings
                assert (all_moves == drawings) == ((n, k) != (9, 4))
            if k == 3 and n % 3:
                assert len(drawings) == number_three_pages(n)
                assert n < 10 or drawings == three_page_drawings(n)                                # the theorem on the number of drawings on three pages
        print(f"k = {k}: optimal drawings up to symmetry:", ", ".join(f"{v} for n = {n}" for n, v in numbers.items()))
    print("k = 2 and n = 5, 7, 9, 11, 13: these are exactly the drawings in the theorem on two pages")
    print("k = 2 and k = 3: these are exactly the drawings in the theorem on three and more pages; for k = 4 and n = 9 there are more")
    print("k = 3 and n = 7, 8, 10, 11, 13, 14: the formula in the theorem on three pages gives the number of drawings for fixed vertices")


def two_pages():
    """the theorem on two pages: the numbers in part (b) and the steps of the proof of part (a)"""
    # numbers of drawings from B. M. Abrego et al., The 2-page crossing number of K_n, Discrete Comput. Geom. 49 (2013), Table 1
    table = {7: 4, 9: 9, 11: 25, 13: 58, 15: 142, 17: 324, 19: 748, 21: 1672, 23: 3736, 25: 8208, 27: 17968, 29: 38944, 31: 84064, 33: 180288, 35: 385216, 37: 819328}
    for n, number in table.items():
        m = n // 2
        up_to_symmetry = (3 * m - 4) * 2 ** (m - 3) + (2 ** ((m - 2) // 2) if m % 2 == 0 else 3 * 2 ** ((m - 3) // 2))
        assert up_to_symmetry == 2 * number
        c0, c1 = [[f for f in diagonals(n) if sum(f) % n == c] for c in (0, m + 1)]
        lam = {f: level(f, n, n) for f in c0 + c1}
        assert sorted(lam[f] for f in c0) == sorted(lam[f] for f in c1) == list(range(1, m))
        assert all(crosses(f, g) == (lam[f] + lam[g] >= m) for f in c0 for g in c1)                # when diagonals of the classes 0 and m + 1 cross
        if n <= 17:
            drawings = two_page_drawings(n)
            assert len(drawings) == n * (3 * m - 4) * 2 ** (m - 3)
            assert number_of_classes(diagonals(n), drawings, n) == number
    print("two pages: the formulas give the numbers of Abrego et al. for all odd n from 7 to 37, and counting the drawings gives the same for n <= 17")
    # the two steps in the first part, and the drawings D and D'
    for m in range(3, 25):
        n = 2 * m + 1
        for l in range(2, n - 1):
            for r in range(1, n):                                                                  # the diagonals (0, l) and (-r, l + r + 1)
                if 2 * r + 1 + l > n - 2:
                    break
                u = max(1, l + r + 1 - m)
                path = [(-r, l + r + 1), (u, l + 1 + m - u), (l, n)]
                assert all(a < c < b < d < a + n and c + d - a - b == m for (a, b), (c, d) in zip(path, path[1:]))
    count = 0
    for n in (7, 9, 11, 13):
        m = n // 2
        for d in two_page_drawings(n):
            for G in d:
                N = neighbours(as_set(diagonals(n), G), n)
                red = lambda a, b: b % n in N[a % n]
                moved = [v for v in range(n) if red(v - 1, v + 1) != red(v - 2, v + 1) and red(v - 1, v + 1) != red(v - 1, v + 2)]
                assert all(red(v - 2, v + 1) == red(v - 1, v + 2) for v in moved)
                new = [set(S) for S in N]                                                          # the page G in the sorted drawing
                for v in moved:
                    for a, b in ((v - 1, v + 1), (v + 1, v - 1)):
                        new[a % n].symmetric_difference_update({b % n})
                # the choices of the vertex 0 such that G contains the diagonals with m - 1 vertices on the shorter side exactly for the classes 1, ..., m
                zero = [t for t in range(n) if all(red(a, a + m) == (1 <= (2 * a + m - 2 * t) % n <= m) for a in range(n))]
                assert len(zero) <= 1
                for t in zero:
                    classes = [{(b in new[a]) for a, b in diagonals(n) if (a + b - 2 * t) % n == c} for c in range(n)]
                    assert all(classes[c] == {1 <= c <= m} for c in range(n) if c not in (0, m + 1))
                    for v in moved:
                        r, H = (2 * v - 2 * t) % n, red(v - 2, v + 1)
                        at = [b % n for b in range(v + 2, v + n - 1) if red(v, b) == H]
                        assert len(at) >= m - 1 and all((b in new[v]) == H for b in at)
                        assert r in (0, m + 1) or (2 <= r <= m - 1 and H and red(v, 2 * t - v) and red(v, 2 * t + m + 1 - v))
                    count += 1
    print(f"two pages, n <= 13: all {count} drawings are as in the proof")


def more_pages():
    """the steps of the proof of the theorem on three and more pages"""
    # part (a): the number of crossings of a sorted drawing
    count = 0
    for n, k in [(7, 2), (7, 3), (8, 3), (9, 4), (10, 3)]:
        m = (n - 1) // k
        good = numberings(n, k)
        examples = numberings(n, k, False) if n == 7 else []
        for P in random.sample(good, 20) + random.sample(examples, min(len(examples), 150)):
            p = {(a, a + l): number(P, n, k, a, a + l) for a in range(-n, 2 * n) for l in range(2, n - 1)}
            assert all(p[b, a + n] == p[a, b] + k for a, b in p if b < n)
            T = {(i, l): min(a for a in range(-n, 2 * n) if p[a, a + l] >= i) for l in range(2, n - 1) for i in range(1, 2 * k + 2)}
            total, ok, triples = 0, True, Counter()
            for l in range(2, n - 1):
                for u in range(1, l):
                    for v in range(1, n - l):
                        d, t = u + v, [T[i + 1, l + v - u] - u - T[i, l] for i in range(1, 2 * k + 1)]
                        equal = sum(p[a, a + l] == p[a + u, a + l + v] for a in range(n))
                        assert equal == sum(max(0, x) for x in t)
                        total += equal
                        triples[d] += 1
                        ok &= all(p[a + u, a + l + v] <= p[a, a + l] + 1 if d <= m else p[a + u, a + l + v] >= p[a, a + l] + 1 for a in range(n))
            assert triples == {d: (d - 1) * (n - 1 - d) for d in range(2, n - 1)}
            crossings = total_crossings({f: p[f] % k for f in diagonals(n)})
            assert 2 * crossings == total and crossings >= Z(k, n) and (crossings == Z(k, n)) == ok
            count += 1
    print(f"three and more pages, (a): the number of crossings is as in the proof, and it is Z_k(n) if and only if the condition holds ({count} numberings)")
    # part (b): one page, the numbers of the long diagonals and the short diagonals
    count = moved = 0
    for n, k, size in [(7, 2, 60), (9, 2, 60), (11, 2, 60), (9, 3, 9), (10, 3, 300), (11, 3, 60), (12, 3, 12), (13, 3, 200)]:
        m = n // k if k > 2 else (n - 1) // k                                                      # the number M in the proof
        D, equal = equality_graphs(n, m)
        drawings = sorted(optimal_drawings(D, equal, k))
        for d in random.sample(drawings, min(size, len(drawings))):
            page = {f: p for p, G in enumerate(d) for f in as_set(D, G)}
            at = lambda a, b: page[tuple(sorted((a % n, b % n)))]
            degree = lambda v, p: sum(at(v, v + l) == p for l in range(2, n - 1))
            for a in range(n):
                for p in range(k):
                    N = [l for l in range(2, n - 1) if at(a, a + l) == p]                          # the neighbours a + l of a
                    assert (len(N) <= m - 1) if at(a - 1, a + 1) == p else (len(N) >= m - 1)
                    assert all(h == g + 1 or g == 2 or h == n - 2 or g - 1 + n - h - 1 <= m - 1 for g, h in zip(N, N[1:]))   # gaps
                    assert m > 3 or all(h == g + 1 or g == 2 or h == n - 2 for g, h in zip(N, N[1:]))
                assert all(at(a, a + l) in (at(a - 1, a + l), at(a, a + l + 1)) for l in range(3, n - 2))
            P = {}
            for a in range(3 * n):
                for l in range(3, n - 2):                                                          # the number of changes of the page on two paths to (a, a + l)
                    ways = [P[x, y] + (at(x, y) != at(a, a + l)) for x, y in ((a, a + l - 1), (a - 1, a + l)) if (x, y) in P]
                    P[a, a + l] = ways[0] if ways else 0
                    assert len(set(ways)) <= 1
            assert all(P[b, a + n] == P[a, b] + k for a, b in P if b < 2 * n)
            assert all((P[f] % k == P[g] % k) == (at(*f) == at(*g)) for f in P for g in ((0, 3), (0, 4), (1, 5)))
            residue = {at(a, b): P[a, b] % k for a, b in P}
            for v in range(n, 2 * n):
                p, q, r = at(v - 1, v + 1), at(v - 2, v + 1), at(v - 1, v + 2)
                if p in (q, r):
                    continue
                i, i2 = P[v - 2, v + 1], P[v - 1, v + 2]
                j = next(j for j in range(i2 + 1, i2 + k + 1) if j % k == residue[p])
                w = next(w for w in range(v + 3, v + n - 2) if P[v, w] == j)
                y = [t for t in range(w, v - 1 + n) if at(v + 1, t) == p]
                assert i2 < j < i + k and all(at(v - 1, t) != p for t in range(v + 2, w)) and at(v + 1, v - 2) != p and len(y) >= m - 1 and all(at(v, t) == p for t in y)
                if q == r:
                    w = next(w for w in range(v + 3, v + n - 2) if P[v, w] == i + 1)
                    y = [t for t in range(w, v - 1 + n) if at(v + 1, t) == q]
                    assert all(at(v - 1, t) == q for t in range(v + 2, w)) and w - v - 2 + len(y) <= m - 1
                    assert all(t in y for t in range(w, v - 1 + n) if at(v, t) == q)
                assert degree(v, p) == m - 1 == min(degree(v, q), degree(v, r))
                moved += 1
            count += 1
    print(f"three and more pages, (b): the steps of the proof hold for {count} drawings, {moved} diagonals had to be moved")
    # part (c)
    for n in range(7, 15):
        sorted_drawings = numberings(n, 3)
        assert {pages_of(P, n, 3) for P in sorted_drawings} == three_classes(n)
        for P in sorted_drawings:
            classes = {}
            for a in range(-n, n):
                for l in range(2, n - 1):
                    classes.setdefault(2 * a + l, []).append(number(P, n, 3, a, a + l))
            assert all(max(classes[c]) <= min(classes[c + 1]) for c in range(n))
    for m in range(2, 12):
        for n in range(3 * m + 1, 3 * m + 4):
            for l in range(2, n - 1):
                for r in range(1, n):                                                              # the diagonals (0, l) and (-r, l + r + 1)
                    if 2 * r + 1 + l > n - 2:
                        break
                    if n == 3 * m + 1:
                        h = l + r
                        u, u2 = -r + min(m - 1, h - 2), l - max(1, h - 2 * m + 2)
                        path = [(-r, l + r + 1), (u, l + r + 1 + m - u - r), (u2, n - m + l - u2), (l, n)]
                        steps = [m, m, m]
                    else:
                        h = l + r + 1
                        u, u2 = max(1, h - 2 * m), h - min(m, h - 2)
                        path = [(0, l), (u, l + m + 1 - u), (u2, n - r - m - 1 + h - u2), (h, n - r)]
                        steps = [m + 1, n - 2 * m - 1, m + 1]
                    for (a, b), (c, d), step in zip(path, path[1:], steps):
                        assert a < c < b < d < a + n and c + d - a - b == step
    # four pages: a sorted optimal drawing of K_14 with five divided classes
    n, k = 14, 4
    cells = [((c - l) // 2, (c + l) // 2) for c in range(n) for l in range(2, n - 1) if (c + l) % 2 == 0]
    P = dict(zip(cells, map(int, "00000000000000001011111111111111111112122222222222222223323333333333333343333")))
    for a, b in cells:
        for c, d in itertools.product(range(a, a + n), range(b, b + n)):
            if c + 2 <= d <= c + n - 2:
                assert number(P, n, k, a, b) <= number(P, n, k, c, d)
    assert total_crossings({(a, b): number(P, n, k, a, b) % k for a, b in diagonals(n)}) == Z(k, n)
    assert sum(len({P[f] for f in cells if sum(f) == c}) > 1 for c in range(n)) == 5
    print("three pages, (c): for 7 <= n <= 14 the sorted optimal drawings are exactly the drawings with three chosen classes, and the three steps in the proof are possible (m <= 11)")
    print("four pages: there is a sorted optimal drawing of K_14 in which five classes are divided between two pages")


def three_pages():
    """the steps of the proof of the theorem on the number of drawings on three pages"""
    for n in range(10, 63):
        if n % 3 == 0:
            continue
        m, s = (n - 1) // 3, n - 3 * ((n - 1) // 3)
        d, total, sums = m + s - 1, 0, [0, 0]                                                      # d is the number delta
        meet = lambda x, y, d: abs(x - y) < d < x + y < 2 * n - d
        for c in (0, 1):
            L = [list(range(2 + e % 2, n - 1, 2)) for e in (c, c + d)]                             # the lengths in class c and in the classes c - d and c + d
            if n <= 26:
                diagonal = lambda e, l: tuple(sorted(((e - l) // 2 % n, (e + l) // 2 % n)))
                cr = lambda e, x, f, y: crosses(diagonal(e, x), diagonal(f, y))
                assert all(cr(c, x, e, y) == meet(x, y, d) for x in L[0] for y in L[1] for e in (c - d, c + d))
                assert all(abs(y - w) >= 2 * d or cr(c - d, y, c + d, w) or any(cr(c, x, c - d, y) and cr(c, x, c + d, w) for x in L[0]) for y in L[1] for w in L[1])
            low, high, middle = [[l for l in M if l <= d] for M in L], [[l for l in M[::-1] if l >= n - d] for M in L], [[l for l in M if d < l < n - d] for M in L]
            a, b = len(low[0]), len(high[0])
            assert (a, b) == (len(low[1]), len(high[1])) and a + b == d - 1
            assert all(meet(x, y, d) for x in middle[0] for y in middle[1]) and all(meet(x, y, 2 * d) for x in middle[1] for y in middle[1])
            t = {}
            for p in (0, 1):                                                                       # p = 0: the numbers t_ij, p = 1: the numbers t'_ij
                for i, y in enumerate(low[1 - p], 1):
                    assert [x for x in low[p] + high[p] if meet(x, y, d)] == low[p][a - i:]
                for j, y in enumerate(high[1 - p], 1):
                    assert [x for x in low[p] + high[p] if meet(x, y, d)] == high[p][b - j:]
                for i in range(a + 1):
                    for j in range(b + 1):
                        t[p, i, j] = sum(not (i and meet(x, low[1 - p][i - 1], d)) and not (j and meet(x, high[1 - p][j - 1], d)) for x in middle[p])
                        mu, nu = i and i - (low[1 - p][0] == 2), j and j - (high[1 - p][0] == n - 2)
                        assert t[p, i, j] == max(0, t[p, 0, 0] - mu - nu)
            pairs = [(i, j) for i in range(a + 1) for j in range(b + 1)]
            first = sum((1 + (i == 0)) * (1 + (j == 0)) * (2 ** t[0, i, j] + 2 ** t[1, i, j] - 1) for i, j in pairs)
            other = 2 * sum(2 ** t[0, i, j] for i, j in pairs if i and j and t[0, i, j]) - 4 * 2 ** t[0, 0, 0]
            S, h, sums = first + other, d // 2, [sums[0] + first, sums[1] + other]
            if c == 0:                                                                             # the numbers for even c in the proof
                assert (d, a, b, t[0, 0, 0], t[1, 0, 0]) == ((2 * h, h, h - 1, h + 1 - s, h + 1 - s) if n % 2 else (2 * h + 1, h, h, h + 2 - s, h + 1 - s))
            number = S * 2 ** d // 8
            assert n > 17 or number == sum(1 for _ in three_sets(n, c))
            total += number
        table = {(1, 1): (24, 8, 22, 4, 4), (1, 2): (12, 6, 12, 4, 0), (0, 1): (34, 8, 26, 4, 6), (0, 2): (17, 6, 15, 4, 2)}[n % 2, s]
        assert sums == [2 * (table[0] * 2 ** h - table[1] * h - table[2]), 2 * (-table[3] * h - table[4])]
        assert n * total == 2 * (number_three_pages(n) - (n * m * 2 ** (m - 2) if s == 1 else 0))  # the average for c = 0 and c = 1
    for n in (16, 17):
        three_page_drawings(n)
    print("three pages: the steps in the proof of the number of drawings hold (n <= 17), and the formulas agree for n <= 62")


def three_pages_symmetry():
    """the number of drawings on three pages up to equivalence, and the steps of the proof"""
    def numbers(n):                                                                                # the numbers N and N' in the theorem
        m, s = (n - 1) // 3, n - 3 * ((n - 1) // 3)
        N = number_three_pages(n) // n
        M = 2 ** ((m - 1) // 2) * 2 if n % 2 else 3 * 2 ** (n // 4) + 4 * 2 ** ((n - 2) // 4) - (9 - s) * 2 ** (m // 2)
        assert M > 0 and M % 2 == 0 and (N + M // 2) % 2 == 0
        return m, s, N, M // 2
    expected = {7: 4, 8: 5, 10: 18, 11: 17, 13: 55, 14: 69, 16: 192, 17: 218}
    assert all((N + N1) // 2 == expected[n] for n in expected for _, _, N, N1 in [numbers(n)])
    # all rotations and reflections for all drawings
    for n in (10, 11, 13, 14):
        D, drawings, ordered = diagonals(n), three_page_drawings(n), three_classes(n)
        index, total = {f: i for i, f in enumerate(D)}, 0
        for reflection, r in itertools.product((0, 1), range(n)):
            if reflection or r:
                image = [1 << index[tuple(sorted(((r - a if reflection else a + r) % n, (r - b if reflection else b + r) % n)))] for a, b in D]
                for d in drawings:
                    if tuple(sorted(sum(x for i, x in enumerate(image) if G >> i & 1) for G in d)) == d:
                        assert d in ordered and (r % 2 or n % 2 if reflection else 2 * r == n)     # only sorted drawings, half turns, and odd r for even n
                        total += 1
        assert total == n * numbers(n)[3] and number_of_classes(D, drawings, n) == expected[n]
    # the numbers of pairs for a class c
    for n in range(10, 63):
        if n % 3 == 0:
            continue
        m, s, N, N1 = numbers(n)
        d, turned, reflected = m + s - 1, 0, 0                                                     # d is the number delta
        h, low = d // 2, {l for l in range(2, n - 1) if 2 * l <= d or 2 * l >= 2 * n - d}
        meet = lambda x, y: abs(x - y) < d < x + y < 2 * n - d
        assert low == {l for l in range(2, n - 1) if not meet(l, l)} and not any(meet(x, y) for x in low for y in low)
        for c in (0, 1):
            L = [range(2 + e % 2, n - 1, 2) for e in (c, c + d)]                                   # the lengths in class c and in the class of Y
            sets = list(three_sets(n, c)) if n <= 17 else []
            if n % 2:
                assert len(low & set(L[0])) == h - 1
                reflected += 2 ** (h - 1)
                if sets:                                                                           # no divided class, or X and Y with the same lengths
                    pairs = [(X, Y) for X, Y, W in sets if not W and (X == Y or (not X and set(Y) == set(L[1])))]
                    assert len(pairs) == 2 ** (h - 1) and all(l in low for X, _ in pairs for l in X)
                continue
            assert all(any(meet(p, q) for p in (x, n - x) for q in (y, n - y)) == (x + y > d and abs(x - y) < d) for x in L[0] for y in L[1] if 2 * x <= n and 2 * y <= n)
            t = [sum(d < l and 2 * l <= n for l in M) for M in L]
            assert t == [(n // 4 if e % 2 == 0 else (n - 2) // 4) - h for e in (c, c + 1)] and all(sum(l <= d for l in M) == h for M in L)
            T = [[t[p]] + [max(0, t[p] - i + (c + p) % 2) for i in range(1, h + 1)] for p in (0, 1)]
            half = 2 ** (h - 1) * (sum((1 + (i == 0)) * (2 ** T[0][i] + 2 ** T[1][i] - 1) for i in range(h + 1)) - 2 * 2 ** t[0])
            turned += half
            one = 2 ** ((n - 2) // 4) if (c + d - n // 2) % 2 else 0                               # one divided class
            longest = [y for y in L[1] if y <= n // 2 - d]
            three = 2 * sum(2 ** i * 2 ** ((n - 2) // 4 - y + 1) for i, y in enumerate(longest)) if (c - n // 2) % 2 else 0    # three divided classes
            assert three in (0, 2 ** (n // 4) - 2 ** (h + 1))
            reflected += one + three
            if sets:
                assert half == sum(all({n - l for l in S} == S for S in t) for t in sets)
                assert one == sum(not X and not W and all((l in Y) != (n - l in Y) for l in L[1]) for X, Y, W in sets)
                assert three == sum(len(W) > 0 and {n - l for l in Y} == W and all((l in X) != (n - l in X) for l in L[0]) for X, Y, W in sets)
        assert n % 2 or turned == 2 * 2 ** (n // 4) + 3 * 2 ** ((n - 2) // 4) - (7 - s) * 2 ** h
        assert turned + reflected == 2 * N1
    print("three pages up to equivalence: the formula agrees with counting the drawings (n <= 14), and the steps in the proof hold (n <= 17, sums for n <= 62)")


def growth(sample=30):
    """the theorem on the growth of the number of drawings: the lower bound, the numbers for four pages and the steps of the proof of the upper bound, for some of the optimal drawings.
    With sample = None the program checks all of them (one minute)."""
    # the lower bound: r classes are divided at random, and the first page begins with a random class
    rng = random.Random(25)
    def blocks(n, k):
        m, s = (n - 1) // k, n % k
        r = min(s, k - s)
        size = [m + 1, m] * r + [m + 1 if s > r else m] * (k - 2 * r)
        assert sum(size) == n
        block = [p for p in range(k) for _ in range(size[p])]
        divided = {sum(size[:2 * j + 1]) - 1: 2 * j for j in range(r)}                             # the last class of every page 2 j
        return r, block, divided
    for n, k in [(7, 3), (11, 4), (14, 4), (15, 4), (17, 5), (18, 5), (22, 5), (21, 6), (26, 6), (33, 6)]:
        r, block, divided = blocks(n, k)
        assert all(sum((a + b) % n == c for a, b in diagonals(n)) >= (n - 4) / 2 for c in range(n))
        for _ in range(5):
            first = rng.randrange(n)
            page = {f: block[(sum(f) - first) % n] for f in diagonals(n)}
            for f in page:
                if (sum(f) - first) % n in divided and rng.random() < 0.5:
                    page[f] += 1
            assert total_crossings(page) == Z(k, n)
    # every drawing is obtained at most r times
    for n, k in [(8, 3), (10, 3), (11, 4), (10, 4)]:
        r, block, divided = blocks(n, k)
        times = {}
        for first in range(n):
            parts = [[f for f in diagonals(n) if (sum(f) - first) % n == c] for c in divided]
            for sets in itertools.product(*[range(1, 2 ** len(p) - 1) for p in parts]):
                page = {f: block[(sum(f) - first) % n] for f in diagonals(n)}
                for p, x in zip(parts, sets):
                    for i, f in enumerate(p):
                        page[f] += x >> i & 1
                key = frozenset(frozenset(f for f in page if page[f] == p) for p in range(k))
                times[key] = times.get(key, 0) + 1
        assert max(times.values()) <= r and len(times) >= n / r * (2 ** ((n - 4) / 2) - 2) ** r
    # the number of pairs of sets in the first window: a set is given by its smallest element and its changes
    for m in range(8, 15):
        for beta in {(3 * m + 1) // 2, 2 * m - 4}:
            for p, q in itertools.product(range(2), repeat=2):
                x, y = [l for l in range(3, beta - 1) if l % 2 == p], [l for l in range(3, beta - 1) if l % 2 == q]
                fits = [sum(1 << j for j, l2 in enumerate(y) if l + l2 <= m + 1 or abs(l - l2) >= m - 2) for l in x]
                pairs = 0
                for w in range(1 << len(x)):
                    left = (1 << len(y)) - 1
                    for i, z in enumerate(fits):
                        if w >> i & 1:
                            left &= z
                    pairs += 4 << bin(left).count("1")
                    assert not w or not left or min(x[w.bit_length() - 1], y[left.bit_length() - 1]) <= m
                assert pairs <= 6 * 2 ** (beta / 2)
    # the upper bound
    some = lambda L: L if sample is None or len(L) <= sample else rng.sample(L, sample)
    numbers = {}
    for n, k in [(9, 2), (11, 2), (13, 2), (13, 3), (14, 3), (16, 3), (13, 4), (15, 4)] + ([(15, 2), (17, 3), (17, 4)] if sample is None else []):
        m, s = (n - 1) // k, n % k
        drawings, D = numberings(n, k), diagonals(n)
        windows = []
        if m >= 4:
            windows = [(m - 1, 3, min(2 * m - 4, n // 2))]
            while windows[-1][2] < n // 2:
                end = windows[-1][2]
                windows.append((end - 1, end + 1, min(end + m - 2, n // 2)))
        for P in some(drawings) if windows else []:
            N = {(c, l): number(P, n, k, (c - l) // 2, (c + l) // 2) for l in range(3, n // 2 + 2) for c in range(l % 2, 7 * n, 2)}
            for lam, alpha, beta in windows:
                zigzag = [N[c, lam + (c + lam) % 2] for c in range(7 * n)]
                assert zigzag == sorted(zigzag)
                low = zigzag[2 * n] + 1
                first = [next(c for c in range(7 * n) if zigzag[c] >= low + i) for i in range(2 * k + 3)]
                e = [first[i + 1] - m - 1 for i in range(2 * k + 2)]
                assert sum(first[i + 1] - first[i] == m + 1 for i in range(2 * k)) == 2 * s
                changes = []
                for i in range(2 * k + 2):
                    assert first[i + 1] - first[i] in (m, m + 1)
                    assert all((N[c, l] >= low + i) == (c > e[i]) for c, l in N if alpha <= l <= beta and c != e[i] and n <= c <= 5 * n)
                    changes.append([l for l in range(alpha, beta - 1) if (e[i], l) in N and (N[e[i], l] >= low + i) != (N[e[i], l + 2] >= low + i)])
                for i in range(2 * k + 1):
                    assert not changes[i + 1] or first[i + 2] - first[i] == 2 * m + 1
                    assert all(l + l2 <= m + 1 or abs(l - l2) >= m - 2 for l in changes[i] for l2 in changes[i + 1])
                    if changes[i] and changes[i + 1]:                                              # both i and i + 1 are free: the first window, and t <= m
                        t, larger = min(changes[i][-1], changes[i + 1][-1]), max(changes[i:i + 2], key=lambda x: x[-1])
                        assert alpha == 3 and t <= m and all(l <= m + 1 - t or l >= m + t - 2 for l in larger)
        every = moves(n, k, {pages_of(P, n, k) for P in drawings})
        numbers[n, k] = len(every)
        # the diagonals {v - 1, v + 1} that do not lie on the page of {v - 2, v + 1}
        if m < 4:
            continue
        for d in some(sorted(every)):
            page = {f: next(p for p in range(k) if d[p] >> i & 1) for i, f in enumerate(D)}
            pg = lambda a, b: page[tuple(sorted((a % n, b % n)))]
            Q = {(0, 3): 0}                                                                        # numbers of the long diagonals: count the changes of the page
            for a in range(3 * n):
                if a:
                    Q[a, a + 3] = Q[a - 1, a + 2] + (pg(a, a + 3) != pg(a - 1, a + 2))
                for b in range(a + 4, a + n - 2):
                    Q[a, b] = Q[a, b - 1] + (pg(a, b) != pg(a, b - 1))
            special = []                                                                           # vertices with exactly m - 1 long diagonals with the same number
            for v in range(n, 2 * n):
                at = [Q[v, t] for t in range(v + 3, v + n - 2)]
                special += [(v, v + 3 + at.index(j), j) for j in set(at) if at.count(j) == m - 1]
                p = pg(v - 1, v + 1)
                if p != pg(v - 2, v + 1) and Q[v - 2, v + 1] == Q[v - 1, v + 2]:
                    assert any(v == v2 and pg(v, w) == p for v2, w, _ in special)
            for (v, w, i), (v2, w2, j) in itertools.combinations(special, 2):
                if i == j and v < v2 and abs((w - v) - (w2 - v2)) <= m - 4:
                    assert w2 <= w and 1 <= v2 + w2 - v - w <= 2
    assert (numbers[13, 4], numbers[15, 4]) == (3367, 4530)
    assert all(N == (n * (3 * ((n - 1) // 2) - 4) * 2 ** ((n - 1) // 2 - 3) if k == 2 else number_three_pages(n)) for (n, k), N in numbers.items() if k < 4)
    assert all(n ** 2 * 2 ** (min(n % k, k - n % k) * n) <= 4 * N ** 2 <= 36 * n ** 2 * 2 ** (min(n % k, k - n % k) * n) for (n, k), N in numbers.items() if k > 2)
    print("k pages: r classes can be divided at the same time, and the steps of the proof of the upper bound hold for", "all" if sample is None else "some of the", "optimal drawings for k = 2, 3, 4 and small n; for four pages there are", ", ".join(f"{numbers[n, 4]} (n = {n})" for n in (13, 15)), "drawings")


def uniqueness():
    """the steps of the proof of Theorem 16(a)"""
    for k in range(3, 8):
        for M in range(3, 12):
            n = k * M
            for l in range(2, n - 3):                                                              # the diagonals (0, l) and (-1, l + 1), and a diagonal (a, b) that crosses both
                a = max(0, l + M - n + 1) + 1
                b = l + M - a
                assert 0 < a < l < b < n and -1 < a < l + 1 < b < n - 1
            for v in range(n):
                blocks = Counter(((v + b) % n) // M for b in range(v + 2, v + n - 1))              # the pages of the diagonals at v
                p = (2 * v % n) // M
                assert blocks[p] <= M - 2 and all(blocks[q] >= M - 1 for q in range(k) if q != p)
    print("k divides n: the steps of the proof are possible (k <= 7, n / k <= 11)")


def divided_class():
    """the standard drawings, and drawings in which one class is divided between two pages (Theorem 16(b))"""
    count = 0
    for k in range(1, 7):
        for n in range(max(2 * k, 4), 22):
            t, pages = random.randrange(n), standard(n, k)
            assert total_crossings({f: pages[(sum(f) + t) % n] for f in diagonals(n)}) == Z(k, n)
            m, s = divmod(n, k)
            if s:
                c = s * (m + 1) - 1                                                                 # last class of the last page with m + 1 classes
                assert pages[c] == s - 1 and pages[c + 1] == s
                for _ in range(3):
                    page = {f: pages[sum(f) % n] if sum(f) % n != c else random.choice([s - 1, s]) for f in diagonals(n)}
                    assert total_crossings(page) == Z(k, n)
                    count += 1
    print(f"standard drawings for k <= 6 and n <= 21, and {count} drawings with a divided class: Z_k(n) crossings")


def triangulations(i, j, n):
    """all triangulations of the polygon with the corners i, ..., j, as sets of diagonals of the n-gon"""
    if j - i < 2:
        return [frozenset()]
    sides = lambda *edges: frozenset(e for e in edges if 2 <= e[1] - e[0] <= n - 2)
    return [S | T | sides((i, c), (c, j)) for c in range(i + 1, j) for S in triangulations(i, c, n) for T in triangulations(c, j, n)]


def few_vertices():
    """the proposition on 2k < n <= 3k: a page has equality in Theorem 2 for m = 2 if and only if it contains a triangulation and every other diagonal crosses exactly one diagonal on the page"""
    number = {5: 10, 6: 38, 7: 154, 8: 654, 9: 2871, 10: 12925}
    for n in number:
        D, equal = equality_graphs(n, 2)
        bit, pages = {f: 1 << i for i, f in enumerate(D)}, set()
        for T in triangulations(0, n - 1, n):
            assert len(T) == n - 3
            other = [f for f in D if f not in T and sum(crosses(f, g) for g in T) == 1]

            def choose(i, chosen):
                if i == len(other):
                    pages.add(sum(bit[f] for f in T) + sum(bit[f] for f in chosen))
                    return
                choose(i + 1, chosen)
                if not any(crosses(other[i], g) for g in chosen):
                    choose(i + 1, chosen + [other[i]])
            choose(0, [])
        assert pages == set(equal) and len(pages) == number[n]
        assert all(Z(k, n) == comb(n, 2) - n - k * (n - 3) for k in range(1, n) if 2 * k < n <= 3 * k)
    for n, k, count in [(5, 2, 5), (7, 3, 49), (8, 3, 56), (9, 3, 3), (9, 4, 885)]:
        assert len(optimal_drawings(*equality_graphs(n, 2), k)) == count
    print("2k < n <= 3k: for n <= 10 the pages with equality in Theorem 2 for m = 2 are exactly the pages in the proposition; for k = 4 and n = 9 they give 885 drawings")


def dense_graphs():
    """drawings of graphs with few missing edges"""
    count = 0
    for k in range(2, 6):
        for n in range(k + 1, 20):
            m = (n - 1) // k
            s, pages = n - k * m, [p for p in range(k) for _ in range(m + (p < n - k * m))]
            page = {f: pages[sum(f) % n] for f in diagonals(n)}
            last = {j * (m + 1) + m for j in range(s)}
            long = [f for f in page if sum(f) % n in last and level(f, n, n) >= m - 1]
            assert 2 * len(long) >= s * (n - 2 * m + 1) or m == 1
            random.shuffle(long)
            for t, f in enumerate(long, 1):
                del page[f]
                if t in (1, len(long) // 2, len(long)):
                    assert total_crossings(page) == Z(k, n) - t * comb(m, 2)
                    count += 1
    print(f"graphs with few missing edges: {count} drawings with Z_k(n) - t m (m - 1) / 2 crossings, as in the last proposition of Section 7")


if __name__ == "__main__":
    start = time.time()
    random.seed(7)
    one_page()
    count_drawings()
    two_pages()
    more_pages()
    three_pages()
    three_pages_symmetry()
    growth()
    uniqueness()
    divided_class()
    dense_graphs()
    few_vertices()
    print(f"all checks passed ({time.time() - start:.0f} seconds)")
