"""Independent checks for Section 7 of the paper "The k-page crossing number of the complete graph".

Python standard library only, all computations in exact integers. Run:  python3 check_optimal.py
The program does not use the Lean proof. The vertices are 0..n-1 on a circle. The sides of the n-gon are left out, because they never cross.
"""
import itertools
import random
import time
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


def lemma_17(G, n, m):
    """parts (a) and (b) of Lemma 17 for all pairs of vertices and all ways to divide the arc from b to a"""
    N = [set() for _ in range(n)]
    for a, b in G:
        N[a].add(b)
        N[b].add(a)
    for a in range(n):
        for d in range(1, n):
            b = (a + d) % n
            z = 0 if b in N[a] else d - 1
            arc = [(b + j) % n for j in range(1, n - d)]
            for cut in range(len(arc) + 1):
                x, y = sum(v in N[a] for v in arc[:cut]), sum(v in N[b] for v in arc[cut:])
                if x and y and z < m and x + y + z > m:
                    return False
                if x < cut and y < len(arc) - cut and x + y + z < m:
                    return False
    return True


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
    for n, m in [(6, 2), (7, 2)]:
        D = diagonals(n)
        good = [G for G in range(1 << len(D)) if lemma_17(as_set(D, G), n, m)]
        assert len(good) == n and all(is_block(as_set(D, G), n, m + 1) for G in good)
    for n in range(6, 16):
        for m in range(2, n // 2):
            assert lemma_17({f for f in diagonals(n) if sum(f) % n < m + 1}, n, m)
    print("Lemma 17 holds for m + 1 consecutive classes, and for n = 6 and n = 7 only for them")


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
        print(f"k = {k}: optimal drawings up to symmetry:", ", ".join(f"{v} for n = {n}" for n, v in numbers.items()))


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
    print(f"graphs with few missing edges: {count} drawings with Z_k(n) - t m (m - 1) / 2 crossings")


if __name__ == "__main__":
    start = time.time()
    random.seed(7)
    one_page()
    count_drawings()
    divided_class()
    dense_graphs()
    print(f"all checks passed ({time.time() - start:.0f} seconds)")
