from itertools import combinations
from math import ceil
pairs=0
for m in range(16,101):
    a=2*m//3;t=m-a
    for u in range(t,min(2*t,a-1)+1):
        p=[(x,u-x) for x in range(t+1) if x<u-x<=t]
        assert len(p)==(2*t-u+1)//2
        a_def={x for q in p for x in q}
        assert len(a_def)==2*len(p) and all(z>=u-t for z in a_def)
        J=range((m+1)//2,min((a+u-1)//2,a-1)+1)
        for v,w in combinations(J,2):
            d=v+w-m
            assert 0<=d<u-t and d not in a_def and a<=m-d<=m
            assert v+w+(m-d)==2*m
            pairs+=1
chains=0
for m in range(16,101):
    a=2*m//3
    for j in range(2,10):
        vals=list(range((m+j-1)//j,min((2*m-a)//j,a-1)+1))
        for size in range(j,len(vals)+1):
            ys=vals[:size]
            indices=list(range(j))
            sums=[sum(ys[z] for z in indices)]
            for i in reversed(range(j)):
                while indices[i]<size-j+i:
                    indices[i]+=1
                    sums.append(sum(ys[z] for z in indices))
            assert len(sums)==j*(size-j)+1
            assert all(x<y for x,y in zip(sums,sums[1:]))
            assert all(a<=2*m-s<=m for s in sums)
            chains+=1
print(f"Verified {pairs:,} disjoint-deficit pair instances and {chains:,} endpoint/count chain instances.")
