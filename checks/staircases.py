"""The five sets B in Section 5.4 and the numbers in Table 4, which are used in the proof of Theorem 5.

For given numbers M and N, the set B contains the pairs (I, 0) and (0, I) with I < N and the pairs (I, K) with 1 <= I, K < N and (2I + 1)(2K + 1)(4M + (I - K)^2) <= 4M^2.
B_J is the set of all pairs (I, K) outside B with (I + J)(K + J) <= M. The numbers are L = |B|, D = sum of |B_J|, the least s with L c <= a_0 + ... + a_{c-1} + s for all c, and mu = D + 2s - L.
Lemma 13 then says that cr(G) >= L t^2 (e - n) - mu t^3 n for all t >= 1.
Python standard library only, all computations in integers or fractions. Run:  python3 staircases.py  (one second)
"""
from fractions import Fraction

TABLE = [(20, 9, 8, 40), (148, 37, 40, 200), (767, 118, 200, 750), (2939, 296, 750, 3200), (15000, 895, 3200, None)]      # M, N, range of e/n


def in_B(I, K, M, N):
    if I * K == 0:
        return I + K < N
    return max(I, K) < N and (2 * I + 1) * (2 * K + 1) * (4 * M + (I - K) ** 2) <= 4 * M * M


def rows(M, N):
    """r[I] is the number of pairs (I, K) in B; the rows are intervals that begin with K = 0, and they do not increase"""
    r, k = [], N
    for I in range(N):
        while not in_B(I, k - 1, M, N):
            k -= 1
        r.append(k)
    return r


def numbers(M, N):
    """L, D, s, mu and the list of the numbers a_c for c <= M + 1"""
    r = rows(M, N)
    assert all(in_B(I, K, M, N) for I in range(N) for K in range(r[I]))                # the pairs in B with first entry I are those with K < r[I]
    assert all(r[r[I] - 1] > I and (r[I] == N or r[r[I]] <= I) for I in range(N))      # B is symmetric
    L = sum(r)
    r += [0] * (M + 2 - N)
    a, D, before = [0], 0, 0
    for c in range(1, M + 2):
        before += r[c - 1]                                                             # pairs in B with I < c
        q = M // c                                                                     # (I, K) in B_J and I + J = c:  r[I] <= K <= q - J
        new = sum(max(0, q - J + 1 - r[c - J]) for J in range(1, min(c, q) + 1))
        D += new
        a.append(before + new)
    s = total = 0
    for x in a:
        total += L - x
        s = max(s, total)
    assert a[-1] == L                                                                  # a_c = L for all c > M
    return L, D, s, D + 2 * s - L, a


def difference(L, mu, z):
    """the function f in the proof of Theorem 5"""
    return (Fraction(4 * L ** 3, 27 * mu ** 2) - Fraction(24, 100)) * z ** 3 + Fraction(128, 100) * z ** 2 - (Fraction(L, 4) - Fraction(328, 100)) * z - (Fraction(mu, 8) - Fraction(176, 100))


if __name__ == "__main__":
    for M, N, low, high in TABLE:
        L, D, s, mu, a = numbers(M, N)
        c = Fraction(4 * L ** 3, 27 * mu ** 2)
        ends = [difference(L, mu, z - 1) for z in (low, high) if z]
        assert min(ends) > 0 and (c > Fraction(24, 100)) == (high is None)
        print(f"M = {M}, N = {N}: L = {L}, D = {D}, s = {s}, mu = {mu}, constant {float(c):.6f}; f at the ends of the range of z: {', '.join(f'{float(x):.1f}' for x in ends)}")
