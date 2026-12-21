# A sharper finite omission bound for the even half-cutoff case

In the setup of Claim C (safe $A$, $|A|\ge q+2$, $q\ge23$; premise
sharp, $A=H$ safe with $h=0$), the finite bound $12h\ge5q-27$ is
sharpened to **$12h\ge5q-12$**: **PROVEN** modulo
Lev/Freiman–Low–Pitman (Claim B) together with Claim A, boundary step
analytic, no finite search. Not Lean-formalized, not peer-reviewed,
does not change the limiting fraction $5/12$, does not settle
Erdős #361. Originality **UNRESOLVED**; no sharpness, priority,
novelty, first, or strongest claim is made. See
[STATUS.md](../STATUS.md) and [prior-art.md](../prior-art.md). Credit:
Cinna Davis prominent, §4 general only (not cited for saturation,
equation (4)/Lemma T4, jump window, $\nu\ge0$, or boundary step);
Zhuang–Li–Cai–Yang §15 Question 3; Alon (1987); Matijasevick; Lev;
Freiman–Low–Pitman — see [Acknowledgments](../ACKNOWLEDGMENTS.md).

## Setup and inputs

Let $q=\lceil m/3\rceil\ge23$, $m=3q-r$, $0\le r\le2$, and
$H=[2q-r,m]\cap\mathbb{Z}$. Assume $A\subseteq[1,m]\cap\mathbb{Z}$
has $|A|\ge q+2$ and no subset summing to $2m$. Set
$h=|H\setminus A|$, $e=5h-2q$, and
$D=5q-12h=(h-5e)/2$.
Let $X=A\cap[1,q]$, $P=X\cap[1,h]$, $p=|P|$, $w=|X|-p$,
$\sigma=\sum_{x\in P}x$, and $T=p(p+1)/2$. We use
[Claim A](corrected-proof.md) to get $e\ge-2$;
[equation (1), G2, the gap bound and the two crossings](claim-b-supplement.md)
for $e>0,D>0$; and the analytic reductions (not the finite stages) in
[the boundary proof](boundary-exclusion.md) and [the direct
proof](claim-c-direct.md) for $e\in\{-2,-1,0\}$; no computation from
boundary-exclusion.md is invoked.
Here and below, subset sums include the empty sum $0$.
We need to show $D\le12$; $D\le0$ is immediate.

## Positive $e$

The [Claim B supplement](claim-b-supplement.md), §§5–8, already gives
$D\le9$ for $w\ge2$ and $D\le12$ for $w=1,\ p\le3$.
In the rest of this section, the geometric setup of its §§1–3 applies,
in particular $2h\le q-5$.

### No large entry ($w=0$)

The empty case and $\sigma>2h$ give $D\le5$ by supplement §5.
Otherwise $p\ge1$, $\sigma\le2h$, and
Crossing 2 gives $3p\ge2D+3e-3$.
Since $\sigma\ge T>2p-2$, the first subset sum $v>2p-2$
and its predecessor $u\le2p-2$ exist. Also $v\le2h\le q-5$,
so G2 gives $v-u\ge2h-2e-2-4p$.

The excess-gap estimate in [boundary proof §2](boundary-exclusion.md)
depends only on $P$: for $P=\{x_1<\dots<x_p\}$ and
$S_{i-1}=\sum_{j<i}x_j$, the ordinary subset-sum gap is bounded
by $\max_i(x_i-S_{i-1})$, and
$$
1+\sigma-T-(x_i-S_{i-1})
=1+\sum_{j<i}(2x_j-j)-i+\sum_{j>i}(x_j-j)
\ge (i-1)(i-2)/2\ge0.
$$
Hence $v-u\le1+2h-T$, so $T\le4p+3+2e$.
If $D\ge13$, the crossing inequality gives $e\le p-8$,
so $p\ge9$ and $T\le6p-13$. The difference $T-(6p-13)$
is positive at $p=9$ and strictly increases for $p\ge9$, a contradiction.

### One large entry ($w=1,\ p\ge4$)

The case $\sigma>2h$ already gives $D\le5$ by supplement §5.
If $\sigma\le2h$ and $h\le2p$, then $T\le4p$ gives $p\le7$,
$h\le14$, and $D<h/2\le7$. Otherwise the unique large entry $x$
has $2p<h<x\le2h\le q-5$. By G2 at $x$,
$\beta=2h-x\le2e+6+2p$, and $\beta\ge0$.

If $\sigma>\beta$, let $u\le\beta<v$ be consecutive subset sums
of $P$ bracketing $\beta$. Then $2h<x+v\le4h<2q$,
so equation (1) gives $x+v\ge2q-2h$.
Thus $v-u\ge2q-4h=h-e$; comparing with the
gap cap $h-p+1$ gives $p\le e+1$.
Since $T>2p$, Crossing 2 applies and yields
$2D+3e-7\le 3p\le3e+3$, so $D\le5$.

If $\sigma\le\beta$, we have $T\le2e+6+2p$, and the same
Crossing 2 gives $2D\le3p+7-3e$. For $p\le6$, $e\ge1$
gives $D\le11$. For $p\ge7$, insert
$e\ge(T-6-2p)/2$ to obtain $D\le(-3p^2+21p+64)/8\le8$;
the quadratic is decreasing for integers $p\ge7$.

## Boundary $e=-2,-1,0$

Only $D\ge13$ needs to be excluded. Use the analytic boundary reductions;
the computations reported in that proof are not invoked.

- **$w\ge2$.** Keep $L=\max(0,3+2e+r)$ in direct proof §4.
  Its inequality $h\ge q-h+2T_g-2g-2j-4-L$, where $T_g=g(g+1)/2$,
  yields $h\le e+8+4j+2L$ (the term $-2g(g-1)\le0$ is dropped). Here $j=0$ for $e<0$ and $j\le1$
  for $e=0$. This gives $h\le8,13,22$, respectively. In all
  three cases $D=(h-5e)/2\le12$.
- **$w=1$.** The analytic reduction in boundary proof §2 yields
  $h\le22$ and $T\le 2e+6+2p$. Thus $e=0$ is already settled.
  For $e<0$, $p\le4$ follows from the latter inequality. In
  the same T4 construction, $k\ge\lceil(h+1)/2\rceil-p\ge5$ since $h\ge16$ under $D\ge13$.
  The below-window loss is at most
  $\max(0,4h-q-r-x)$; using $x\ge2h-2e-6-2p$ and
  $q-2h-2e=D$ makes it at most $\max(0,6+2p-D-r)$.
  If $D\ge13$, this is at most one, and the above-window loss
  $L$ is at most three. The T4 inequality then gives
  $h\le2e+9+4p-2T+4\le13$ (using $e\le-1$), since $4p-2T=3p-p^2\le2$.
  On the other hand $D\ge13$ implies $h\ge26+5e\ge16$.
- **$w=0$.** Boundary proof §2 gives $\sigma\le2h$,
  $h\le3p+2e+3$, and $1\le p\le7$; its excess-gap argument (stated
  there for $p\ge8$, but using only $p\ge1$, $\sigma>2p-2$,
  $\sigma\le2h$) also gives $T\le4p+3+2e$ for every $p\ge1$.
  We have $h\equiv e\pmod2$. For $e=0$, $h\le24$.
  For $e=-2$, $p\le6$ since $T=28>27$ at $p=7$.
  Thus $h\le17$ and $D\ge13$ forces $h=16,p=6$.
  For $e=-1$, $h\le22$ and $D\ge13$ forces $h=21,p=7$.
  In those two cases G2 applied at the first subset sum above $2p-2$
  requires a gap of at least $g=2h-2e-2-4p$, respectively $10$ and $14$.
  The gap lemma gives an $i$ with $x_i-S_{i-1}\ge g$.
  For $i\ge4$ this quantity is at most
  $h-p+i-i(i-1)/2\le h-p-2$, strictly less than $g$.
  For $i\le3$, at least $p-2$ entries are $\ge g$, so
  $\sigma\ge(p-2)g>2h$ in both cases, a contradiction.

All branches give $D\le12$, as claimed. In integer terms this is
$h\ge\lceil(5q-12)/12\rceil$, one or two more omissions than
$\lceil(5q-27)/12\rceil$ (never equal). Against Claim A's integer
minimum $\lceil(2q-2)/5\rceil$ it is higher at 61 of $q=23..123$,
equal at 39, and lower at $q=24$ (9 against 10); it sharpens the
$5q-27$ bound, and an equal integer minimum is not an improvement.
The combined bound is the maximum of the two. The threshold and
asymptotic fraction are unchanged. This note does not claim analytic exclusion of every
boundary case.

Project direction: Trent (trentmeta). Proof development and checking
were AI-assisted. See [Acknowledgments](../ACKNOWLEDGMENTS.md) for
credit to Cinna Davis and the other sources used by the underlying
proofs. No collaboration or endorsement is implied.
