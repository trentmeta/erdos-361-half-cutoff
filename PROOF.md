# An explicit omission bound for the half-cutoff question

Status: finite claim as proved below, even `n=2m≥32`, conditional on
safe `A` with `|A|>|H|` (i.e. `|A|≥q+2` for `q=ceil(m/3)`; sharp,
since `A=H` is safe with no omissions). Not peer-reviewed. Originality
**UNRESOLVED**; no novelty/priority/first/strongest claim. Superseded
in constant for `q≥23` by Claim A (`5h>2q−3`, PROVEN and
Lean-formalized) and Claims B/C (`12h≥5q−27`, sharpened to
`12h≥5q−12`, PROVEN modulo Lev/Freiman–Low–Pitman, not Lean); full
boundary exclusion is separately COMPUTATIONALLY VERIFIED. See
[STATUS.md](STATUS.md). AI systems assisted with proof auditing,
computation, and drafting. Credit: Cinna Davis (prominent, §4 general
only; not cited for the saturation step, equation (4)/Lemma T4, the
jump window, `ν≥0`, or the boundary step), Zhuang–Li–Cai–Yang §15
Question 3, Alon (1987), Matijasevick, Lev, Freiman–Low–Pitman — see
[ACKNOWLEDGMENTS.md](ACKNOWLEDGMENTS.md).

Let n=2m ≥32, a=floor(2m/3), t=m−a, and H={a,…,m}, of size t+1. Suppose A⊆{1,…,m} avoids 2m as a sum of distinct elements, and |A|>|H|. Put k=|H\A|. For k≥1 let q be the largest integer with q(q+1)/2≤2k.

**Finite claim.** The two inequalities `6k ≤ 2t−1` and `5k+2q ≤ 4t−m+1` cannot both hold. Also k=0 is impossible. In particular, for every fixed ε>0, for all sufficiently large m any such counterexample must omit more than a (1/5−ε) fraction of H. This file alone does not prove the `2/5` bound or answer the all-even `n≥32` question. In this repository the `2/5` bound is now Claim A (`5h>2q−3`, `q≥23`, PROVEN and Lean-formalized), Claims B/C give `5/12` modulo Lev/FLP, and the all-even exact-formula question remains UNRESOLVED; see [STATUS.md](STATUS.md).

## 1. A disjoint-pair observation

In [0,R] the numbers of distinct unordered pairs with sum s is min(floor((s+1)/2),floor((2R−s+1)/2)) for 0≤s≤2R. (List the smaller term from max(0,s−R) through floor((s−1)/2).) These pairs are disjoint. After b deletions in [0,R], all sums in [2b+1, 2R−2b−1] still occur. Reflect H by x↦m−x, so R=t. Thus no subset of A outside H can have a sum in [2k+1,2t−2k−1]: such a sum p plus two distinct present high terms totaling 2m−p would be forbidden.

If k=0, any outsider 1≤x<a≤2t gives such a sum, proving this case. For k≥1 and the stated inequalities, all selected outsiders are ≤2k or ≥2t−2k. The same latter lower bound holds for members of H because a∈{2t−2,2t−1,2t}. Also 2k<a. Let E=A∩[1,2k]. If its sum exceeds 2k, its shortest increasing prefix exceeding 2k has sum p∈[2k+1,4k]. This interval is within the forbidden interval by 6k≤2t−1. Consequently the total of E is at most 2k, and |E|≤q.

## 2. Limit the number of selected middle terms

Set v=m−k−2q, T=m−v−1=k+2q−1, and let M=|A∩[2k+1,v]|. We show M≤v−a+1. Suppose otherwise. The conditions imply v−a+2≥3: indeed k+2q≤4t−m+1−4k, so v−a+2=t−k−2q+2≥m−3t+1+4k≥3. In particular there are at least three middle terms x1<x2<x3.

Here is the restricted three-sum argument. (Davis's Section 4 restricted-sum argument is credited generally in ACKNOWLEDGMENTS.md; step-level correspondence is UNRESOLVED and §4 is not cited for this step.) If M distinct positive integers x1<…<xM≤v satisfy s≥3(v−M)+6 and s−x1−x2≤v, then three of them sum to s. To see this, put w=s−x1. Since x_i≤v−M+i, w≥2(v−M)+5≥x2+x3. The second condition ensures w−x2≤v. In [x2,v] the floor((w−2x2+1)/2) distinct pairs summing to w are disjoint. A set avoiding them has at most v+1−floor((w+1)/2) ≤ M−2 entries there, but x2,…,xM give M−1.

Apply this with s=2m. Since M≥v−a+2, 3(v−M)+6≤3a≤2m. As x1≥2t−2k and x2≥x1+1, 2m−x1−x2≤2m−4t+4k−1≤v by 5k+2q≤4t−m+1. The three-sum contradiction proves the middle bound.

## 3. Force a pair in the very top block

Let h=|(v,m]\A|. Here v≥a and h≤k. From |A|>m−a+1 and the middle bound we obtain |E|≥h+1; thus h≤q−1. The sum of E is at least (h+1)(h+2)/2≥2h+1. Its shortest prefix exceeding 2h has sum p∈[2h+1,2h+2k]. Because T=k+2q−1 and h≤q−1, this interval is contained in [2h+1,2T−2h−1]. Reflect (v,m] by x↦m−x to [0,T]. The disjoint-pair observation completes the sum to 2m, contradiction.

Finally q=O(√k), t+1=|H| and 4t−m+1=t+O(1). For all k≤(1/5−ε)|H| both inequalities hold for large t; this gives the fractional statement.

## Scope and prior sources

The inclusive half-cutoff and target n≥32 come from [Zhuang–Li–Cai–Yang, Section 15, question (3), p. 56](https://arxiv.org/pdf/2612.28414#page=56). They report exact even checks from 32 through 100. [Davis's manuscript, Theorem 1](https://github.com/1337isnot1337/solved-conjectures/blob/d169ea9/results/erdos-361-critical/PROOF.md) gives the eventual formula without a numerical threshold. Davis's Section 4 restricted-sum argument is credited generally (see ACKNOWLEDGMENTS.md); it is not cited for the restricted-sum tool used above, and step-level correspondence is UNRESOLVED. The finite hole bound is not a claim of priority; originality is UNRESOLVED.

Small-target warning: for n=22, A={2,6,7,8,10,11} avoids 22 and beats H={7,8,9,10,11} while omitting just one of the five elements of H. A 40% claim for every even target is false; that example says nothing against a draft restricted to n≥32.
