"""Check the finite arithmetic used by QUARTER.md."""
from itertools import combinations
param=0
for m in range(16,401):
    a=2*m//3;t=m-a;r=3*t-m
    for k in range(1,t//4+1):
        for S in range(2*k+1):
            p=(S+1)//2;L=2*t-2*k+2*p
            for e in range(p+1):
                if (S==0)!=(e==0) or e*(e+1)//2>S: continue
                T=p+e;v=m-T-1
                assert a>2*k and v-a+2>=3
                assert 2*min(a,L)>=m+T
                assert 2*m>=3*a
                if e:
                    assert 2*T-2*(e-1)-1>=S
                param+=1
for k in range(2,21):
    t=4*k;S=2*k;u=6*k
    def pairs(s):
        return [set((x,s-x)) for x in range(t+1) if 0<=x<s-x<=t]
    a,b=pairs(S),pairs(u)
    assert len(a)==len(b)==k and set.union(*a)&set.union(*b)=={S}
    assert 2*k-1>k
print(f"Exact middle/top arithmetic checked on {param:,} finite parameter cases; one-vertex boundary checked for k=2..20.")
