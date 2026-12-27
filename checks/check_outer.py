#!/usr/bin/env python3
"""Checks for Proposition 7(b): if every edge is crossed at most q <= (20s)^2 times, there are at most (28s+3) n edges.
1. Step 1: how often an edge is counted (all positions of its ends), and the inequality on random graphs.
2. Step 3: the count of the edges that touch P and R on random graphs, and the last implication for small integers.
3. Step 4: all formulas and inequalities, for every m and many values of s (exact integers).
4. The statement itself for ladders and complete graphs (this is only a plausibility check)."""
import random, itertools
rng = random.Random(7)

# ---------------------------------------------------------------- step 1
def lam(E, lo, hi):
    """edges between {lo..hi-1} and the vertices that are neither in it nor lo-1 or hi"""
    inside = lambda v: lo <= v < hi
    border = lambda v: v == lo-1 or v == hi
    return sum(1 for u, v in E if (inside(u) and not inside(v) and not border(v)) or (inside(v) and not inside(u) and not border(u)))

def step1():
    # J = {a..b-1}, x < y in J; one vertex or more for each of the nine kinds of positions
    a, b, x, y = 3, 14, 6, 10          # 0,1 outside, 2 border, 3..5 before x, 6=x, 7..9 between, 10=y, 11..13 after y, 14 border, 15,16 outside
    X = set(range(a-1, x+1)); Y = set(range(y, b+1))
    bad = set()
    for u, v in itertools.combinations(range(17), 2):
        E = [(u, v)]
        left = lam(E, x+1, b) + lam(E, a, y); right = lam(E, a, b) + lam(E, x+1, y)
        if left > right: bad.add((u, v))
        if (u, v) in ((x, y), (a-1, b)): assert left == right == 0
    assert all(u in X and v in Y for u, v in bad)
    # random graphs, any positions
    for _ in range(3000):
        n = rng.randint(4, 14)
        E = [p for p in itertools.combinations(range(n), 2) if rng.random() < .5]
        a, x, y, b = sorted(rng.sample(range(n+1), 4))
        E = [(u, v) for u, v in E if not (a-1 <= u <= x and y <= v <= b)]
        assert lam(E, x+1, b) + lam(E, a, y) <= lam(E, a, b) + lam(E, x+1, y)
        for u, v in E:       # lambda of the vertices between the ends = number of crossings
            assert lam(E, u+1, v) == sum(1 for p, r in E if u < p < v < r or p < u < r < v)
    print("step 1: ok")

# ---------------------------------------------------------------- step 3
def step3():
    for _ in range(3000):
        n = rng.randint(6, 16); dens = rng.random()
        E = {p for p in itertools.combinations(range(n), 2) if rng.random() < dens}
        x, y, z = sorted(rng.sample(range(n), 3))
        E |= {(x, y), (y, z)}
        P, R = set(range(x+1, y)), set(range(y+1, z)); p, r = len(P), len(R)
        q = max(lam(E, x+1, y), lam(E, y+1, z)); g = sum(1 for u, v in E if u in P and v in R)
        touch = sum(1 for u, v in E if u in P or u in R or v in P or v in R)
        assert 2*touch <= p*(p+3) + r*(r+3) + 2*(2*q-g)
    for K in (1, 3, 10, 59):
        for T in range(1, 45):
            for i in range(T+1):
                d = abs(T-2*i)
                for w in range(0, 2*T+5):
                    if T*T < K*w + (d+w)**2: assert (K+2*T)*w >= 4*i*(T-i)
    for p in range(30):
        for r in range(30):
            c, q, g = rng.randint(3, 60), rng.randint(0, 900), rng.randint(0, 900)
            assert 2*p*r + 2*c*(p+r) - p*(p+3) - r*(r+3) - 4*q == (2*c-3)*(p+r) - (p-r)**2 - 4*q
    print("step 3: ok")

# ---------------------------------------------------------------- step 4
def step4(S):
    for s in S:
        q, c, l = 400*s*s, 28*s+3, 35*s
        assert c*70*s - q - 2*l == 1560*s*s + 140*s > l*(l-1)
        margin = None
        for m in range(l, 2*l+1):
            N2 = m*(m-1) - 2*(c*m - q - 2*l + 1)
            D = N2 - 2*(m-l)**2
            assert D == -m*m + (84*s-7)*m - 1650*s*s + 140*s - 2
            right = (2*c-3)*(m-3) - 4*q - N2
            assert right == -m*m + (112*s+10)*m - 2400*s*s - 308*s - 7
            if m >= 53*s: assert D < 0; continue
            if m < 39*s: T = m-1-18*s
            elif m < 49*s: T = 21*s if (m-1-21*s) % 2 == 0 else 21*s-1
            else: T = 17*s if (m-1-17*s) % 2 == 0 else 17*s-1
            assert (m-1-T) % 2 == 0
            h = (m-1-T)//2
            assert T >= 1 and h >= 9*s and T <= 21*s and m <= h + l and m+1+T <= 70*s
            if 49*s <= m: assert h >= 16*s
            assert T*T <= right and T*T <= (2*c-3+2*T)*h
            assert sum(i*(T-i) for i in range(T+1))*6 == T**3-T if s < 5 else True
            LHS, RHS = 4*(T**3-T), 3*(56*s+3+2*T)*D
            assert LHS > RHS
            if m < 39*s:
                D0 = -T*T + 48*s*T - 462*s*s
                assert T >= 17*s-1 and D == D0 - 9*T + 62*s - 10 and D <= D0 - 91*s and D0 <= 114*s*s
                b = 10*(T-18*s)**2*(T+24*s) + 108*s*s*T - 144*s**3
                assert b == 4*T**3 - 3*(56*s+2*T)*D0
                assert LHS - RHS >= b + 23000*s*s > 0
            elif m < 49*s:
                assert D <= 114*s*s - 154*s + 11
                assert RHS <= 33516*s**3 - 44250*s*s + 1848*s + 99 < 37044*s**3 - 5292*s*s + 168*s <= LHS
            else:
                assert D <= 65*s*s - 203*s
                assert RHS <= max(0, 17550*s**3 - 54225*s*s) and 19652*s**3 - 3468*s*s <= LHS
            margin = min(margin, (LHS-RHS)/LHS) if margin is not None else (LHS-RHS)/LHS
        if s in (1, 5, 50): print(f"  s={s}: smallest relative margin in the last step {margin:.4f}")
    print("step 4: ok for s in", S[0], "..", S[-1])

# ---------------------------------------------------------------- the statement for two families
def crossings_max(n, E):
    best = 0
    for u, v in E: best = max(best, sum(1 for p, r in E if u < p < v < r or p < u < r < v))
    return best

def family():
    for w in range(1, 5):
        for M in (w, 2*w, 3*w+1, 12):
            if M < w: continue
            pos = lambda r, side: r if side == 0 else 2*M-1-r
            E = set()
            for r1 in range(M):
                for r2 in range(M):
                    if abs(r1-r2) <= w:
                        for t1 in (0, 1):
                            for t2 in (0, 1):
                                a, b = pos(r1, t1), pos(r2, t2)
                                if a < b: E.add((a, b))
            n = 2*M; q = crossings_max(n, E); s = 1
            while (20*s)**2 < q: s += 1
            assert q <= max(w*(3*w-2), 0) and len(E) == (4*w+1)*M - 2*w*(w+1) and len(E) <= (28*s+3)*n
    for n in range(4, 200):
        q = ((n-2)//2)*((n-1)//2); s = 1
        while (20*s)**2 < q: s += 1
        assert n*(n-1)//2 <= (28*s+3)*n
    print("ladders and complete graphs: ok")

if __name__ == "__main__":
    step1(); step3(); step4(list(range(1, 81))); family()
