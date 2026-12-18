# A one-third asymptotic omission bound for the even half cutoff

Let the even target be n=2m≥32, put a=floor(2m/3), t=m−a, r=3t−m∈{0,1,2}, and H=[a,m]∩Z. Thus a=2t−r. Suppose A⊆[1,m] avoids 2m as a sum of distinct elements and |A|>|H|. Write k=|H\A|. The [quarter bound](https://github.com/trentmeta/erdos-361-half-cutoff/blob/43694fc204adb311ad80f2a647fea5976e5537f2/QUARTER.md) already says 4k>t.

**New finite gate.** Set
```text
q = largest integer e such that e(e+1)/2 ≤ 2k
b = floor((t−r)/2)
j = max(0, 2k−r−b).
```
No such A exists if **6k≤2t−1** and **k≥2q+2j+2**. In particular, combined with the quarter bound, for every fixed ε>0 and all sufficiently large m, any counterexample omits more than (1/3−ε)|H|. This is not an exact one-third bound at small finite sizes, not the proposed 40%, and not a proof of the underlying conjecture.

## Proof

1. Reflect H by x↦m−x to [0,t]. For a given s∈[0,2t], the distinct pairs in [0,t] summing to s are disjoint. Their count is min(floor((s+1)/2), floor((2t−s+1)/2)). With only k holes, this means every s from 2k+1 to 2t−2k−1 is still a sum of two selected deficits. A subset of A outside H cannot have sum s in that interval, otherwise adding the corresponding two high elements gives 2m.
2. In particular, every outsider is either ≤2k or ≥2t−2k. Put E=A∩[1,2k]. Here E is outside H (for k≥1 and 6k≤2t−1, 2k<a). Its sum is at most 2k: otherwise take a shortest prefix whose sum exceeds 2k, with sum no greater than 4k≤2t−2k−1, contrary to step 1. Hence |E|≤q. Since |A|>|H|, there are at least k+1 outsiders in all and at least k+1−q large outsiders.
3. Write each large outsider u as a−y, where 1≤y≤2k−r. Keep only those with y≤b, deleting at most j outsiders. If ℓ of them remain, ℓ≥k+1−q−j. For any distinct retained y,z, the number 2t+y+z lies in H: it is at least a and at most 2t+2b≤3t−r=m. It must be a hole, because otherwise (a−y)+(a−z)+(2t+y+z)=2m using three distinct entries.
4. Sort the retained y values as y1<…<yℓ. The strictly increasing chain of sums y1+y2,…,y1+yℓ,y2+yℓ,…,yℓ−1+yℓ gives at least 2ℓ−3 distinct holes. If k≥2q+2j+2, then 2ℓ−3≥2k−2q−2j−1>k, and ℓ≥2. This contradicts the hole budget.

For the asymptotic consequence, k≤t/4 is already excluded. If t/4<k≤(1/3−ε)t for fixed ε>0, then q=O(√t), 2j≤4k−t+1, and for large t both 6k≤2t−1 and t−3k≥2q+3 hold. The latter implies the second finite gate inequality. Replacing t by |H|=t+1 gives the stated asymptotic fraction with arbitrarily small adjustment of ε.

## Scope and prior work

The target is [Zhuang–Li–Cai–Yang, §15 question (3)](https://arxiv.org/pdf/2612.28414#page=56). [Davis’s eventual half-cutoff theorem](https://itsdavis.com/solved-conjectures/results/erdos-361-critical/) gives the exact eventual formula, without an explicit starting threshold. The new gate here is a quantitative conditional restriction on finite counterexamples; its first improvement over the existing quarter gate is printed by third_check.py. This note does not assert priority or a solution to the full problem.

Project direction: Trent (trentmeta). Dot and an independent AI reviewer assisted with deriving and checking the proof. Not peer-reviewed.
