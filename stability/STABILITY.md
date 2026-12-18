# A 9/26 asymptotic omission bound and an exact finite gate

Let the even target be n=2m≥32. Put a=floor(2m/3), t=m−a, r=3t−m∈{0,1,2}, and H=[a,m]∩Z. A counterexample is A⊆[1,m] with |A|>|H| and no distinct subset summing to 2m. Let k=|H\A|. Call elements below a outsiders.

**Claim:** Every sequence of counterexamples with m→∞ has liminf k/|H|≥9/26≈34.615%. This means a bound of 9/26 minus any fixed positive epsilon for sufficiently large m, not exact 34.615% at every finite target. It improves the earlier one-third gate. It is not a solution to the all-even threshold.

We use the [previous quarter proof](https://github.com/trentmeta/erdos-361-half-cutoff/blob/43694fc204adb311ad80f2a647fea5976e5537f2/QUARTER.md) and the separately reviewed one-third gate in THIRD.md. The elementary restricted-sum chain used below is not a new additive-combinatorics theorem.

## 1. Finite profile inequality

Assume t/4<k<t/2. Reflect H by x↦m−x. All deficit sums in [2k+1, 2t−2k−1] are represented by a pair of distinct included high elements: for each sum in this band, there are at least k+1 disjoint candidate pairs in [0,t]. Thus no subset of outsiders sums to this band. Every individual outsider is therefore in [1,2k] or at least L=2t−2k. Let e be the number in [1,2k], U=ceil(m/2)−1, f=floor((t+r)/2), and I=[L,U]∩Z. In the range we need its length d=2k−f is positive. Let g=|I\A| and c=|A∩[U+1,a−1]|. Because 2k<t<U+1 and L>2k, these categories partition the outsiders. Hence k+1≤e+d−g+c.

A pair of distinct high outsiders (in [U+1,a−1]) sums to a number in [m,2m−a]; its complement to 2m is a hole in H. The monotone chain of pairs over c sorted numbers gives at least 2c−3 distinct sums when c≥2. This yields c≤(k+3)/2, also true if c≤1.

The sums of three distinct numbers from A∩I lie in [3L+3,3U−3]. For b=d−g≥3, at least 3(b−3)+1 sums are distinct by the restricted-sum chain (advance one index at a time). The full integer interval has 3d−8 slots, hence misses at most 3g sums. If b<3 this same missing-sum bound is automatic, with an empty interval counted as zero slots. Its reflection R=[2m−3U+3,2m−3L−3] therefore contains at most 3g selected high outsiders: each would otherwise complete a triple from the disjoint band I.

At most δ points of [U+1,a−1] can lie outside R, where δ=(6 if m is even, 4 if m is odd)+max(0,2t+r+2−6k). This follows by subtracting the two interval endpoints (also gives an upper bound if R is empty). Thus c≤3g+δ. Substitution into the outsider count gives
```text
4k + 3e + δ ≥ 3 floor((t+r)/2).
```
This exact inequality is useful on its own: if e=o(t), then k≥(3/8−o(1))t, since the preceding one-third result ensures δ=o(t) whenever k<t/3, and δ=O(1) otherwise.

## 2. Bound the small-outside population

Put W=2t−4k−1. In the asymptotic cases below W≥0. The sum of A∩[1,min(2k,W)] is at most 2k: if greater, its shortest prefix crossing 2k would have sum at most 2k+W=2t−2k−1, in the forbidden band. Its cardinality is at most q=max{e:e(e+1)/2≤2k}=O(√t).

If k<t/3, then W≥2k and all e small outsiders are covered by q. If t/3≤k<2t/5, the remaining small outsiders lie in [W+1,2k]=[2t−4k,2k]. Every member of this interval exceeds k. Any two distinct such selected outsiders sum to >2k, so their sum must be ≥2t−2k to avoid the forbidden band. At most one can be below t−k. Thus the rest occupy at most 3k−t+2 positions, and
```text
e ≤ q + 3k − t + 2.
```

## 3. Take the asymptotic consequence carefully

If an offending sequence had a subsequence of ratios k/t converging below 9/26, its limit β is at least 1/3 by the previous gate and below 2/5. If k<t/3 infinitely often on this subsequence, the limit is exactly 1/3, e≤q=o(t), and δ=o(t), which contradicts the profile inequality since 4/3<3/2. Otherwise pass to k≥t/3, where δ≤10 and the new bound on e applies. The profile inequality gives 13k≥3t+3f−3q−6−δ. Dividing by t yields β≥(3+3/2)/13=9/26, contradiction. Since |H|=t+1, this establishes the claim.

Prior context: [Zhuang–Li–Cai–Yang, §15(3)](https://arxiv.org/pdf/2612.28414#page=56) asks for the exact threshold; [Davis’s proof](https://itsdavis.com/solved-conjectures/results/erdos-361-critical/proof/) establishes an eventual formula, without a numerical threshold. This note offers a conditional quantitative restriction useful for the explicit finite-threshold question. No novelty claim. Project direction: Trent (trentmeta); proof and verification AI-assisted.
