"""One way to find the numbers in KPageCrossing/Table.lean: a linear program for conditions (15) and (16) of the paper, and rounding.

Needs NumPy and SciPy (solver HiGHS). Run:  python3 one_page_table.py  (about one minute)
Another version of the solver can give other numbers. The proof uses only the conditions, and these are checked in integers by Lean and by check.py.
"""
from math import ceil, floor

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

W, K, ENDS = 64, 330, [14, 28, 46]        # unit of length, last index, last strip m of each of the three sequences v_m


def solve():
    """minimize B such that g(c) >= (A c - B) / 2 with A = 3 W^2; variables h_0..h_K, three sequences v, B"""
    A, S, J, N = 3 * W * W, len(ENDS), ENDS[-1], (K + 1) * (len(ENDS) + 1) + 1
    i, k = np.triu_indices(K + 1)
    rows, cols, vals, rhs, r = [], [], [], [], 0

    def pairs(offsets):                   # sum of the entries i and k of the given sequences <= i k
        nonlocal r
        for o in offsets:
            for index in (i, k):
                rows.append(np.arange(len(i)) + r), cols.append(index + o), vals.append(np.ones(len(i)))
        rhs.append((i * k).astype(float))
        r += len(i)

    def single(entries, bound):
        nonlocal r
        rows.append(np.full(len(entries), r)), cols.append(np.array(list(entries))), vals.append(np.array(list(entries.values()), float))
        rhs.append(np.array([bound]))
        r += 1

    pairs([0])
    for s in range(1, S + 1):
        pairs([(K + 1) * s])
        pairs([0, (K + 1) * s])
        for j in range(K):                # v is non-decreasing
            single({(K + 1) * s + j: 1, (K + 1) * s + j + 1: -1}, 0.0)
    for c in range(K + J + 1):            # (16)
        entries = {N - 1: -0.5}
        for j in range(c):
            entries[min(j, K)] = entries.get(min(j, K), 0) - 1
        for m in range(1, J + 1):
            s = next(s for s, end in enumerate(ENDS, 1) if m <= end)
            q = (K + 1) * s + min(max(c - m, 0), K)
            entries[q] = entries.get(q, 0) - 1
        single(entries, -A / 2 * c)
    single({K: -1}, -A / 2)
    matrix = coo_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(r, N)).tocsr()
    x = linprog(np.eye(N)[-1], A_ub=matrix, b_ub=np.concatenate(rhs), bounds=[(None, None)] * N, method="highs-ipm").x
    return x[:K + 1], [x[(K + 1) * s:(K + 1) * (s + 1)] for s in range(1, S + 1)]


def needed(sequence):
    """the smallest integer z with sequence[i] + sequence[k] <= i k + 2 z"""
    return (max(sequence[i] + sequence[k] - i * k for i in range(K + 1) for k in range(i, K + 1)) + 1) // 2


def main():
    h, vs = solve()
    H = [max(0, floor(x - min(h) + 1e-7)) for x in h]
    V = [[floor(x - v[0] + 1e-7) for x in np.maximum.accumulate(v)] for v in vs]
    h0 = needed(H)
    v0 = [max(needed(v), needed([a + b for a, b in zip(H, v)]) - h0, 0) for v in V]
    strip = [next(s for s, end in enumerate(ENDS) if m < end) for m in range(ENDS[-1])]
    g, total = [], 0
    for c in range(K + ENDS[-1] + 2):
        g.append(total + sum(V[s][min(max(c - m - 1, 0), K)] - v0[s] for m, s in enumerate(strip)))
        total += H[min(c, K)] - h0
    best = max((4 * (2 * a) ** 3 / (27 * (2 * b) ** 2), a, b) for a in range(W * W, H[K] - h0 + 1) for b in [max(a * c - x for c, x in enumerate(g))])
    print("h_i + h0:", H)
    for s in range(len(ENDS)):
        print(f"v_i + v0 for sequence {s + 1}:", V[s])
    print(f"h0 = {h0}, v0 = {v0}, alpha = {best[1]}, beta = {best[2]}, constant {best[0]:.5f}")


if __name__ == "__main__":
    main()
