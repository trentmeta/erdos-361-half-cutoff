#!/usr/bin/env python3
"""Agent 10 independent checker. Shares no code with Agent 2's check_jump.py.

Checks:
1. J2 two-matching minimum vertex covers via BFS 2-colouring + augmenting-path
   maximum matching (Koenig), a different method from Agent 2's component DP.
2. J1 jump-window examples by brute subset sums.
3. J3 exact-constant algebra on integer grids (loss cap, slack/residue/d>=2
   conclusions, saturation recovery criterion).
4. Lev / Freiman-Low-Pitman branch inequalities used to close saturation,
   on all integer (q,h) with e=5h-2q>0, h<5q/12, q<=4000.
5. Saturation nu-omission example and B_good naive-bound counterexample.
"""
import math
from collections import deque

# ---------- 1. two-matching min vertex cover via Koenig ----------
def matching_edges(q, z):
    return [(d, z - d) for d in range(q + 1) if 0 <= z - d <= q and d < z - d]

def min_cover_two_matchings(q, a, b):
    adj = {v: set() for v in range(q + 1)}
    for z in (a, b):
        for u, v in matching_edges(q, z):
            adj[u].add(v); adj[v].add(u)
    # BFS 2-colouring (union of two matchings: paths / even cycles)
    color = {}
    for s in range(q + 1):
        if s in color: continue
        color[s] = 0; dq = deque([s])
        while dq:
            u = dq.popleft()
            for v in adj[u]:
                if v not in color:
                    color[v] = 1 - color[u]; dq.append(v)
                else:
                    assert color[v] != color[u], "not bipartite"
    left = [v for v in range(q + 1) if color[v] == 0]
    match_r = {}
    def augment(u, seen):
        for v in adj[u]:
            if v in seen: continue
            seen.add(v)
            if v not in match_r or augment(match_r[v], seen):
                match_r[v] = u; return True
        return False
    size = 0
    for u in left:
        if augment(u, set()): size += 1
    return size  # Koenig: min vertex cover = max matching

print("== J2 two-matching minima (Koenig, independent of Agent 2 DP) ==")
for q, h, a, b, expect in [(120,50,100,140,59),(120,50,100,147,50),
                           (120,50,96,144,48),(60,25,50,70,29),(60,25,50,75,25)]:
    got = min_cover_two_matchings(q, a, b)
    print(f"q={q} h={h} a={a} b={b} min_cover={got} extra={got-h} expect={expect}")
    assert got == expect

# matching size formula
for q in range(1, 80):
    for z in range(0, 2*q + 1):
        assert len(matching_edges(q, z)) == math.ceil(min(z, 2*q - z) / 2)
print("matching size formula ceil(min(z,2q-z)/2): OK q<80")

# ---------- 2. J1 examples ----------
print("\n== J1 jump examples ==")
def subset_sums(X):
    s = {0}
    for x in X: s |= {t + x for t in list(s)}
    return sorted(s)
for q, h, X in [(60,25,[24,26,50]),(120,50,[49,51,100]),(48,20,[19,21,40])]:
    ss = subset_sums(X)
    forb = [z for z in ss if 2*h < z < 2*q - 2*h and z <= 2*q]
    W = [z for z in ss if 2*q - 2*h <= z <= 3*h]
    print(f"q={q} h={h} X={X} sums={ss} forbidden={forb} W={W} |W|={3*h-(2*q-2*h)+1} e+1={5*h-2*q+1}")
    assert not forb and W

# ---------- 3. J3 algebra ----------
print("\n== J3 exact constants (algebra identities) ==")
# slack case: h >= q-h-4-(2e+5), e=5h-2q  =>  12h >= 5q-9
# residue R>=2: h >= (q-h-4)+(2q-4h-4)-(3e+3) => 21h >= 9q-11
# d>=2,R=1: h >= q-h-4-(3e+3)/2-2 => 19h >= 8q-15
for q in range(23, 500):
    for h in range(1, q):
        e = 5*h - 2*q
        if e <= 0: continue
        assert (q - h - 4 - (2*e + 5)) == (5*q - 11*h - 9)
        assert (q - h - 4) + (2*q - 4*h - 4) - (3*e + 3) == 9*q - 20*h - 11
        # 19h>=8q-15 equivalent to h >= q-h-4-(3e+3)/2-2
        assert abs((q - h - 4 - (3*e + 3)/2 - 2) - (8*q - 17*h - 15)/2) < 1e-9
print("slack: 12h>=5q-9 ; residue R>=2: 21h>=9q-11 ; d>=2: 19h>=8q-15  (identities OK)")

# loss cap: Lambda <= max(0,e-1-dm-gm)+max(0,2e+3+r-dp-gp) <= 3e+2+r-min(slack,e-1)
import random
random.seed(361)
worst = -10**9
for _ in range(200000):
    e = random.randint(1, 200); r = random.randint(0, 2)
    dm = random.randint(1, 300); dp = random.randint(0, 300)
    gm = random.randint(0, 300); gp = random.randint(0, 300)
    slack = dm + dp + gm + gp
    cap = max(0, e - 1 - dm - gm) + max(0, 2*e + 3 + r - dp - gp)
    bound = 3*e + 2 + r - min(slack, e - 1)
    worst = max(worst, cap - bound)
    assert cap <= bound
print(f"loss cap <= 3e+2+r-min(slack,e-1): OK, worst slack in bound = {-worst}")

# ---------- 4. Lev / FLP saturation branches ----------
print("\n== saturation closure branches (integer grid) ==")
theta = (1 + math.sqrt(5)) / 2
min_diff_flp = 1e9; min_diff_lev_mid = 1e9; cases = 0
for q in range(23, 4001):
    for h in range(1, q):
        e = 5*h - 2*q
        if e <= 0 or 12*h >= 5*q: continue
        cases += 1
        k_min = q - 2*h  # exact from b<=3h-q, N0>=q-h-4
        assert k_min >= 3
        # FLP branch l>=2k-2: extra>=k/2-2, need >= e-3+r-slack, r<=2, slack>=1
        need_max = e - 3 + 2 - 1
        min_diff_flp = min(min_diff_flp, k_min/2 - 2 - need_max)
        # Lev mid branch l=2k-4,2k-3: extra>=(theta-1)k-3
        min_diff_lev_mid = min(min_diff_lev_mid, (theta - 1)*k_min - 3 - need_max)
print(f"(q,h) cases e>0,h<5q/12,q<=4000: {cases}")
print(f"FLP branch min(extra-need) = {min_diff_flp:.4f}  (>0 required)")
print(f"Lev golden branch min(extra-need) = {min_diff_lev_mid:.4f}  (>0 required)")
assert min_diff_flp > 0 and min_diff_lev_mid > 0
# Lev low branch l<=2k-5 margin: diff >= e/4 + 13.75 - r + slack > 0 (algebra in report)
print("Lev low branch margin >= e/4+11.75 > 0 (algebra, see report)")

# ---------- 5. nu-omission + B_good counterexamples ----------
print("\n== saturation nu-omission example ==")
q, h, r = 120, 50, 0; e = 5*h - 2*q; m = 3*q - r
Y = list(range(143, 203)); B = list(range(71, 101))
k, b = len(Y), len(B); N0 = 2*k + b - 4
U = sorted({y1 + y2 for i, y1 in enumerate(Y) for y2 in Y[i+1:]})
S = sorted({u + bb for u in U for bb in B})
extra = len(S) - N0; nu = N0 - (q - h - 4)
slack = (U[0] - 2*(2*q - 2*h)) + ((8*h + 3) - U[-1]) + (B[0] - (q - h + 1)) + (2*h - B[-1])
tau = len([s for s in S if m <= s <= m + q])
print(f"q={q} h={h} e={e} k={k} b={b} N0={N0} nu={nu} extra={extra} slack={slack} tau={tau}")
print(f"extra<e and slack<e-1, yet nu+extra={nu+extra} >> e-3+r-slack={e-3+r-slack}; tau={tau}>h={h}")
assert extra < e and slack < e - 1 and nu + extra >= e - 3 + r - slack and tau > h

print("\n== B_good naive bound counterexample (abstract X, eq.(1) holds) ==")
q, h = 120, 50
small = [46, 47, 48, 49, 50]; large = [94, 95, 96, 97, 98, 99, 100]
X = small + large; p, w = len(small), len(large); T = p*(p+1)//2
ss = subset_sums(X)
forb = [z for z in ss if z <= 2*q and 2*h < z < 2*q - 2*h]
ss_small = subset_sums(small)
B_good = sorted({l + t for l in large[1:] for t in ss_small if l + t <= 2*h})
s = max(z for z in ss if z <= q); a = len(X)
print(f"X={X} p={p} w={w} T={T} forbidden_subset_sums={forb}")
print(f"B_good={B_good} |B_good|={len(B_good)} vs naive w+T-1={w+T-1}; s={s} a={a}")
print(f"k lower bound ceil(s/2)+1-a={math.ceil(s/2)+1-a}; N0 lower={2*(math.ceil(s/2)+1-a)+len(B_good)-4} vs q-h-4={q-h-4}")
assert not forb and len(B_good) < w + T - 1
print("\nALL CHECKS PASSED")
