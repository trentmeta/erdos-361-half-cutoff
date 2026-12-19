#!/usr/bin/env python3
"""Independent verifier (shares no code with exact_solver.cpp or Agent 1).

Checks:
1. Brute-force exact maximum F(2m) for m<=18 by enumerating all subsets,
   compared against ceil(m/3)+1 and known exceptions (m=11,12,15).
2. Interval H=[72,109] at m=109 is safe, |H|=38, so F(218)>=38;
   a counterexample to F(218)=38 would be a safe set of size 39=q+2.
   The omission bound at m=109 (h>=15 for any safe 39-set) is a strictly
   weaker statement than F(218)=38 (no safe 39-set at all).
3. Arithmetic/coverage of the repository CSV claim as read from the public
   repo on 2026-12-18: 94 even targets 32..218, exact_maximum=ceil(n/6)+1,
   supporting-run segments 32-148 / 150-178 / 180-218.
"""
import itertools, math

def safe(A, target):
    reach = {0}
    for x in A:
        reach |= {s + x for s in list(reach) if s + x <= target}
    return target not in reach

print("== brute force exact maxima m<=18 ==")
for m in range(3, 19):
    best = 0; ex = None
    vals = list(range(1, m + 1))
    for r in range(m + 1):
        for A in itertools.combinations(vals, r):
            if r > best and safe(A, 2 * m):
                best = r; ex = A
    formula = math.ceil(m / 3) + 1
    print(f"m={m} n={2*m} F={best} ceil(m/3)+1={formula} "
          f"{'MATCH' if best == formula else 'EXCEPTION'} example={list(ex)}")

print("\n== m=109 / n=218 distinction ==")
m, q = 109, math.ceil(109 / 3)
H = list(range(72, 110))
print(f"q={q} |H|={len(H)} H safe vs 218: {safe(H, 218)} "
      f"(pairs max {109+108}, triples min {72+73+74})")
print(f"F(218) >= {len(H)}; F(218)=38 iff no safe A with |A|=39=q+2")
print(f"omission bound: any safe 39-set has h>=ceil((2q-2)/5)="
      f"{math.ceil((2*q-2)/5)}, i.e. keeps <=23 of H, >=16 outsiders; "
      f"this does NOT rule out h>=15 safe 39-sets")

print("\n== repo CSV arithmetic (as read 2026-12-18) ==")
targets = list(range(32, 219, 2))
print(f"even targets 32..218: {len(targets)} (32..216: {len(range(32,217,2))})")
bad = [n for n in targets if math.ceil(n / 6) + 1 != (n // 2 + 2) // 3 + 1]
print(f"ceil(n/6)+1 == ceil(m/3)+1 for all: {not bad}")
segs = [("earlier gap search", 32, 148), ("interval+quarter", 150, 178),
        ("no-quarter interval", 180, 218)]
for name, lo, hi in segs:
    print(f"{name}: {lo}..{hi} = {len(range(lo, hi+1, 2))} targets")
print(f"218 row: exact_maximum={math.ceil(218/6)+1} (not 39; 39=q+2 is the "
      f"counterexample size ruled out)")
