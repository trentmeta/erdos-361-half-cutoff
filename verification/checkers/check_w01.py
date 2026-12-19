"""Independent finite checker for Agent 13 algebra/gap bounds.
Verifies only finite arithmetic instances; general proof is analytic in REPORT.md.
"""
import itertools, math
checked=0
for h in range(1,13):
  for p in range(1,h+1):
    for P in itertools.combinations(range(1,h+1),p):
      S=[0]
      for x in P: S.append(S[-1]+x)
      G=max(P[i]-S[i] for i in range(p))
      assert G<=h-p+1,(h,P,G)
      sums=sorted({sum(c) for r in range(p+1) for c in itertools.combinations(P,r)})
      assert all(sums[i+1]-sums[i]<=G for i in range(len(sums)-1))
      checked+=1
print(f"gap bound + gap lemma instances checked: {checked}",flush=True)
best={}
for h in range(1,4001):
  for D in range(1,h//2+1,1):
    if (12*h+D)%5 or (h-2*D)%5: continue
    q=(12*h+D)//5; e=(h-2*D)//5
    if e<=0: continue
    assert e==5*h-2*q and D==5*q-12*h
    # p existence: lower bound Lp, upper bound Up (None=infinite via p(p+1)<=4h)
    p_le=int((math.isqrt(16*h+1)-1)//2)  # max p with p(p+1)<=4h approx; verify adjust
    while (p_le+1)*(p_le+2)<=4*h: p_le+=1
    while p_le*(p_le+1)>4*h: p_le-=1
    def exists(lo,hi,pmin=1):
      return max(lo,pmin)<=hi
    cases={
      "w0_total_gt": exists(math.ceil((h-2*e-3)/3), e+1),
      "w0_total_le": exists(math.ceil((h-2*e-3)/3), p_le),
      "w1p4_sigma_gt": exists(math.ceil((h-2*e-7)/3), e+1, 4),
      "w1p4_sigma_le": exists(math.ceil((h-2*e-7)/3), p_le, 4),
    }
    for name,ok in cases.items():
      if ok and D>best.get(name,(-1,))[0]: best[name]=(D,h,q,e)
for name in sorted(best): print(name,"max D on grid:",best[name])
assert best["w0_total_gt"][0]<=3 and best["w0_total_le"][0]<=22
assert best["w1p4_sigma_gt"][0]<=5 and best["w1p4_sigma_le"][0]<=27
mx=0
for h in range(1,5000):
  for D in range(1,h//2+1):
    if (h-2*D)%5: continue
    e=(h-2*D)//5
    if e<=0: continue
    for p in range(4):
      if D>6+2*p and 4*e>=h-4*p-14: mx=max(mx,D)
print("w1 p<=3 T4-algebra max D on grid:",mx); assert mx<=16
print("ALL CHECKS PASS")
