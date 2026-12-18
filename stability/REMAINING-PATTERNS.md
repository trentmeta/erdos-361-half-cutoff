# Forced-hole constraints beyond the one-third gate

Notation: let the target be n=2m≥32, set a=floor(2m/3), t=m−a, H=[a,m]∩Z, and let k=|H\A|. Suppose A⊆[1,m] avoids 2m as a sum of distinct elements and is larger than H. An **outsider** means an element of A below a. A hole means an element of H not in A. These are conditional constraints on specific patterns; neither improves the universal one-third omission bound on its own.

## A. Dense outsider bands consume holes

For j≥2 define I_j=[ceil(m/j), floor((2m−a)/j)]∩[1,a−1]. If ℓ≥j outsiders belong to I_j, then **k≥j(ℓ−j)+1**.

Every sum S of j distinct such outsiders lies between m and 2m−a. Consequently 2m−S is in H and must be missing, since it is distinct from all j outsiders. Different sums force different holes. In a sorted list of ℓ distinct numbers, one can move from the first j indices to the last j indices by one index-increment at a time, first increasing the rightmost index to its final value and then continuing left. The indices stay strictly ordered, and there are j(ℓ−j) increments. Thus this gives j(ℓ−j)+1 different sums. This is the standard elementary restricted-sum chain; the contribution is the stated finite forbidden-sum filter.

Do not add counts across overlapping bands without checking that their forced-hole sets are disjoint.

## B. A lower outsider can rule out a cluster of higher outsiders

Take an outsider u with t≤u≤2t. Let ℓ count the selected outsiders in J=[ceil(m/2),floor((a+u−1)/2)]∩[1,a−1]. Then

```text
k ≥ floor((2t−u+1)/2) + max(0, 2ℓ−3).
```

Reflect H by x↦m−x. The disjoint deficit pairs summing to u in [0,t] force floor((2t−u+1)/2) holes, all with deficits ≥u−t. Separately each pair of distinct outsiders v,w in J forces a hole at 2m−v−w. It is in H: its deficit v+w−m is between 0 and u−t−1≤t−1. These lie strictly below the deficits used for the first set of holes. The chain in A for j=2 gives at least max(0,2ℓ−3) distinct such holes. The two counts can therefore be added without overlap.

Example: at n=218, H=[72,109], t=37. If a hypothetical counterexample omits exactly 13 elements of H and contains the outsider 50, it can select at most two of 55,…,60: that fixed outsider already forces 12 holes. This is an illustration of the structural inequality independently of the full exact calculation at 218.

These conditions adapt distinct-sum counting to the [half-cutoff question in §15(3)](https://arxiv.org/pdf/2612.28414#page=56). Related prior work uses missing-element counts, including [Davis's proof, §§3–5](https://itsdavis.com/solved-conjectures/results/erdos-361-critical/proof/); no claim of novelty or threshold resolution.
