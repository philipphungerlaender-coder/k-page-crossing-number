"""The numbers 25 and 108 in Section 5.4: a search over all pairs (a, b) of small numbers.

For the sets R: ik <= a and E_j: ik > a, (i + j)(k + j) <= b, the proof of Lemma 13 gives cr(G) >= A t^2 e - (B t^3 + C t^2) n for all t >= 1, and this gives the constant 4 A^3 / (27 B^2)
in Theorem 5. For every a the program prints the best b. Python standard library only, all computations in integers. Run:  python3 hyperbola_search.py  (one second)
"""


def best_bound(a, b):
    """(constant, A, B, C) for the best integer A"""
    first = [a // i for i in range(1, a + 1)]                    # first[i - 1]: number of k with ik <= a
    size = sum(first)
    top = b // 2
    second, triples = [0] * (top + 2), 0                         # second[c]: number of triples with i + j = c + 1
    for j in range(1, top):
        for i in range(1, top - j + 1):
            count = b // (i + j) - j - a // i                    # k > a / i and k <= b / (i + j) - j
            if count > 0:
                second[i + j - 1] += count
                triples += count
    best = (0, 0, 0, 0)
    numbers, total = [], 0
    for c in range(max(a, top) + 2):
        numbers.append(total + (second[c] if c <= top else 0))
        total += first[c] if c < a else 0
    for A in range(size, size - 6, -1):                          # Psi(p) >= (A p t^2 - B t^3 - C t^2) / 2
        s, worst = 0, 0                                          # partial sums of (A + size) / 2 - a_c, doubled
        for x in numbers:
            s += A + size - 2 * x
            worst = max(worst, s)
        C = A + size                                             # doubled
        B = 2 * worst - C + 2 * triples                          # doubled
        best = max(best, (4 * A ** 3 * 4 / (27 * B * B), A, B / 2, C / 2))
    return best


if __name__ == "__main__":
    for a in range(10, 46):
        (c, A, B, C), b = max(((best_bound(a, b), -b) for b in range(2 * a, 6 * a)))
        print(f"a = {a}, b = {-b}: constant {c:.5f}, cr >= {A} t^2 e - ({B:g} t^3 + {C:g} t^2) n")
