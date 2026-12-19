"""Agent 16 separate checker, no shared code with Agents 1/2/10/12/13.
(1) Exact abstract counterexample to Excess bound (Large r_B case).
(2) sigma_G lemma + B=L'+Sigma G + |Sigma G|>=T_g+1, structured feasible X.
(3) nu>=gamma_-+g(g-1) algebra grid.
Finite checks only; general proof analytic in REPORT.md.
"""
import math, itertools

def analyze(q,h,X,Y,r=0):
    e=5*h-2*q; W0=3*h-q+1; X=sorted(X); Y=sorted(Y)
    P=[x for x in X if x<=h]; L=[x for x in X if x>h]
    bits=1
    for x in X: bits|=bits<<x
    eq1=not(bits & (((1<<(2*q-2*h))-1)^((1<<(2*h+1))-1)))
    s=max(z for z in range(q+1) if (bits>>z)&1)
    bp=1
    for x in P: bp|=bp<<x
    B=sorted({l+t for l in L[1:] for t in range(2*h+1) if (bp>>t)&1 and l+t<=2*h})
    R=cur=1
    for i in range(1,len(B)):
        cur=cur+1 if B[i]==B[i-1]+1 else 1; R=max(R,cur)
    k=len(Y); U=sorted({Y[i]+Y[j] for i in range(k) for j in range(i+1,k)})
    Excess=sum(max(0,U[i+1]-U[i]-R) for i in range(len(U)-1))
    gm=min(B)-(q-h+1); gp=2*h-max(B)
    RHS=R+W0+e+9+gm+gp-r
    S={u+b for u in U for b in B}
    N0=2*k+len(B)-4; nu=N0-(q-h-4); extra=len(S)-N0
    slack=((Y[0]+Y[1])-2*(2*q-2*h))+((8*h+3)-(Y[-1]+Y[-2]))+gm+gp
    F=nu+extra+slack-(e-3+r)
    rB=len(S)-len(U)-len(B)+1
    return dict(e=e,W0=W0,eq1=eq1,s=s,alpha=2*h-s,w=len(L),g=len(P),a=len(X),k=k,
                kmin=math.ceil(s/2)+1-len(X),B=B,R=R,U=U,Excess=Excess,RHS=RHS,
                viol=Excess-RHS,nu=nu,extra=extra,slack=slack,F=F,rB=rB,
                minUB=min(len(U),len(B)),gm=gm,gp=gp,lo=2*q-2*h,hi=s+2*h+2)

print("== (1) exact Excess counterexample, Large case ==")
q,h=2401,1000
# L'=[1402,2000] missing 24 points, one every 25; l1=1400
missing={1402+25*i for i in range(1,24)}  # 1427,...,1977 (23 points)
print("missing",len(missing),sorted(missing)[:3],sorted(missing)[-3:])
L=[1400]+[x for x in range(1402,2001) if x not in missing]
X=L; lo,hi=2802,4002; k=425
Y=list(range(lo,lo+212))+list(range(hi-212,hi+1))  # 212+213
assert len(Y)==425 and len(set(Y))==425
d=analyze(q,h,X,Y,r=0)
for kk in ['e','W0','eq1','s','alpha','w','g','a','k','kmin','R','Excess','RHS','viol','nu','extra','slack','F','rB','minUB','gm','gp','lo','hi']:
    print(kk,d[kk])
print("|B|",len(d['B']),"|U|",len(d['U']),"B range",d['B'][0],d['B'][-1])
print("U gaps >R:",[d['U'][i+1]-d['U'][i] for i in range(len(d['U'])-1) if d['U'][i+1]-d['U'][i]>d['R']])
assert d['eq1'] and d['k']>=d['kmin'] and d['viol']>0
assert d['rB']>=d['minUB']-2, "Large case"
assert d['nu']>=0 and d['F']>0
print("Excess REFUTED abstractly; nu>=0, F>0, Large r_B: OK")

print("\n== (2) sigma_G / B structure / |Sigma G| ==")
cnt=0
for g in range(7):
    for G in itertools.combinations(range(1,10),g):
        S={0}
        for x in G: S|={s+x for s in list(S)}
        assert len(S)>=g*(g+1)//2+1; cnt+=1
print("|Sigma G|>=T_g+1 cases",cnt)
checked=0; minnu=10**9
for q,h in [(121,50),(61,25),(41,17),(27,11),(241,100)]:
    e=5*h-2*q; W0=3*h-q+1
    Gs=[[]]+[list(range(1,g+1)) for g in range(1,9)]+[list(range(2,2*g+1,2)) for g in range(1,7)]+[list(range(1,2*g,2)) for g in range(1,7)]
    Ls=[]
    for w in range(2,W0+1):
        Ls.append(list(range(2*h-w+1,2*h+1)))
        L=list(range(2*h-2*(w-1),2*h+1,2))
        if L[0]>h: Ls.append(L)
    for G in Gs:
        for L in Ls:
            X=sorted(set(G+L))
            if len(X)!=len(G)+len(L): continue
            bits=1
            for x in X: bits|=bits<<x
            if bits & (((1<<(2*q-2*h))-1)^((1<<(2*h+1))-1)): continue
            if G and max(G)>2*h-L[1]: continue  # j>0, excluded
            sig=sum(G); assert sig<=2*h-L[-1],(q,h,G,L)
            SG={0}
            for x in G: SG|={s+x for s in list(SG)}
            B={l+t for l in L[1:] for t in SG}
            assert max(B)<=2*h and len(B)>=len(L)-1+len(G)*(len(G)+1)//2
            # nu lower bound with k=kmin, s from X
            s=max(z for z in range(q+1) if (bits>>z)&1)
            if s>2*h: continue
            kmin=math.ceil(s/2)+1-len(X)
            nu_lb=2*kmin+len(B)-q+h
            gm=L[1]-(q-h+1)
            assert nu_lb>=gm+len(G)*(len(G)-1),(q,h,G,L,nu_lb,gm)
            minnu=min(minnu,nu_lb); checked+=1
print("structured feasible j=0 X cases",checked,"min nu_lb",minnu,"OK")

print("\n== (3) nu algebra grid ==")
worst=10**9
for g in range(0,200):
    Tg=g*(g+1)//2
    for gm in range(0,50):
        # nu>=gm+u'-alpha-2g+Tg, alpha<=u'-Tg  => nu>=gm+2Tg-2g=gm+g(g-1)
        worst=min(worst,gm+2*Tg-2*g-(gm+g*(g-1)))
assert worst==0
print("nu>=gamma_-+g(g-1)>=0 algebra OK")
print("\nALL CHECKS PASSED")
