from math import isqrt
def norm(m,k):
    t=m-m*2//3;r=3*t-m;L=2*t-2*k
    U=(m+1)//2-1; a=2*t-r; W=2*t-4*k-1
    f=(t+r)//2;d=2*k-f
    delta=(6 if m%2==0 else 4)+max(0,2*t+r+2-6*k)
    return t,r,a,L,U,W,f,d,delta
cases=high=0
for m in range(16,501):
    for k in range(1,m):
        t,r,a,L,U,W,f,d,delta=norm(m,k)
        if not t/4<k<t/2 or W<0 or d<=0: continue
        assert 2*k<U+1 and 2*k<L and d==U-L+1
        lo,hi=2*m-3*U+3,2*m-3*L-3
        band=range(U+1,a)
        assert sum(not lo<=h<=hi for h in band)<=delta
        if 3*k>=t and 5*k<2*t:
            assert L>=W+1>k and 2*(t-k-1)<L
            assert len(range(t-k,2*k+1))+1==3*k-t+2
        if 3*k<t:assert W>=2*k
        for b in (0,1,2,d): # size cases; chain gives lower bound when b>=3
            if b>d:continue
            g=d-b
            assert max(0,hi-lo+1)-max(0,3*(b-3)+1 if b>=3 else 0)<=3*g
        cases+=1;high+=len(band)
print(f"Verified endpoint and slack inequalities for {cases:,} finite cases, containing {high:,} high-band positions.")
