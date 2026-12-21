# Strengthened omission bound: a quarter of the top interval, to rounding

Status: finite quarter bound as proved below, even `n=2m≥32`,
conditional on safe `A` with `|A|>|H|` (i.e. `|A|≥q+2` for
`q=ceil(m/3)`; sharp, since `A=H` is safe with no omissions).
Not peer-reviewed. Originality **UNRESOLVED**; no novelty/priority/first/
strongest claim. Superseded in constant for `q≥23` by Claim A (`2/5`,
PROVEN + Lean) and Claims B/C (`5/12`, `12h≥5q−12`, PROVEN modulo
Lev/FLP, not Lean); see [STATUS.md](STATUS.md). Full boundary exclusion
is separately COMPUTATIONALLY VERIFIED.

**Claim.** Let n=2m≥32, let a=floor(2m/3), t=m−a, and H=[a,m]∩Z. If A⊆[1,m] avoids 2m as a sum of distinct elements and |A|>|H|, then k=|H\A| satisfies **4k>t**. Equivalently at least ceil(|H|/4) members of H must be missing, since |H|=t+1 and 4k is an integer. This is stronger than the initial one-fifth result in PROOF.md, weaker than the later explicit bound in [Claim A](proof/corrected-proof.md) on that result’s range, and not a proof of the all-n maximality question.

## 1. A low sum and a large outsider force holes in different places

Assume instead 4k≤t. Reflect H by x↦m−x into the deficits [0,t]. In that interval there are min(floor((s+1)/2),floor((2t−s+1)/2)) disjoint pairs with sum s (see PROOF.md). A subset of A outside H cannot sum to any s∈[2k+1,2t−2k−1], since otherwise a surviving pair in H completes 2m. If k=0, this forbids every outsider x<a, since a≤2t. Hence assume k≥1.

Every outsider is either in E=A∩[1,2k] or at least 2t−2k. Write e=|E| and S=sum(E). If S>2k, the shortest prefix of E with sum >2k lies in [2k+1,4k], inside the forbidden interval because 4k≤t and k≥1. Thus S≤2k. Put p=ceil(S/2), which lies in [0,k]. Since the positive integers in E are distinct, e≤p (including e=0). For S>0, the p pairs summing to S in [0,t] force at least p holes in [0,S]. For S=0, this statement is empty.

A large outsider u≥2t−2k forces floor((2t−u+1)/2) holes among pairs with supports in [u−t,t]. We have u≤a−1≤2t−1, and u−t≥t−2k≥2k≥S. So the large-outsider pair support is disjoint from the low-sum support, except potentially for the single shared endpoint when t=4k, S=2k and u=2t−2k. In that exceptional case both matchings have k edges, requiring at least 2k−1 holes in their union. Here k≥2 because m≥16 gives t≥6, so 2k−1>k, impossible. In all remaining cases the supports are disjoint, so floor((2t−u+1)/2)≤k−p. Rearranging gives **u≥L=2t−2k+2p**.

## 2. The middle block cannot beat the standard interval

Set T=p+e≤2p≤2k and v=m−T−1. The top block (v,m] therefore reflects into [0,T]. Every selected item larger than 2k is at least min(a,L). (An outsider has the bound L, and an item in H is at least a.) Note 2k<a and v≥a, since 4k≤t and t≥6.

We have 2 min(a,L)≥m+T. If L≤a this follows from 2L−m−T=(4t−m−4k)+(4p−T)≥0, since m≤3t and 4k≤t. If L>a, write r=3t−m∈{0,1,2} so a=2t−r. Then p=k, because for p≤k−1 we would have L≤2t−2≤a. Here 2a−m−T=t−r−T≥4k−2−2k≥0.

Let M=|A∩[2k+1,v]|. If M≥v−a+2=t−T+1≥3, then its smallest two elements x1<x2 satisfy x1+x2≥2 min(a,L)+1, so 2m−x1−x2≤v. In addition 3(v−M)+6≤3a≤2m. The restricted three-sum lemma proved in Section 2 of PROOF.md gives three distinct middle elements summing to 2m. (Davis's Section 4 restricted-sum argument is credited generally in ACKNOWLEDGMENTS.md; step-level correspondence is UNRESOLVED and §4 is not cited for this or any specific step here.) This is impossible, so M≤v−a+1.

## 3. Finish with two top elements

Let h be the number of holes in (v,m]. Comparing |A| to |H| using the middle-block bound gives e≥h+1. If E is empty this is already impossible. Otherwise S≥(h+1)(h+2)/2≥2h+1, and 2T−2h−1=2p+2e−2h−1≥2p+1≥S. Consequently S lies in [2h+1,2T−2h−1], the range of guaranteed surviving pair sums in the top deficits [0,T]. Reflect back and add all of E to the two selected top elements to obtain sum 2m, contradiction. This proves the claim including the exact rounding.

Scope: [Zhuang–Li–Cai–Yang §15(3)](https://arxiv.org/pdf/2612.28414#page=56) asks for maximality at every even n≥32. Their finite search and Davis's eventual result do not by themselves give that threshold. This is a finite conditional exclusion, not a novelty claim (originality UNRESOLVED) or a resolution. See [STATUS.md](STATUS.md) and [Claim A](proof/corrected-proof.md) for the later explicit bounds on their stated ranges (`2/5` PROVEN + Lean; `5/12` modulo Lev/FLP). AI systems assisted with proof auditing, computation, and drafting. Credit: Cinna Davis (prominent, §4 general only), Zhuang–Li–Cai–Yang §15 Question 3, Alon (1987), Matijasevick, Lev, Freiman–Low–Pitman — see [ACKNOWLEDGMENTS.md](ACKNOWLEDGMENTS.md).
