# Full boundary exclusion (stronger statement, computer-assisted)

Status labels are exact. AI assistance is disclosed; this is not
peer-reviewed. No novelty, priority, first, or strongest-known claim is
made; originality is **UNRESOLVED** (see [`../prior-art.md`](../prior-art.md)). This work is
a respectful continuation of existing research: Cinna Davis's eventual
exact formula is credited prominently (unreviewed, no effective
threshold; if correct, stronger eventually/asymptotically than anything
here); Zhuang–Li–Cai–Yang §15 Question 3 p. 56, Alon (1987), and
Matijasevick are credited in [`../ACKNOWLEDGMENTS.md`](../ACKNOWLEDGMENTS.md). Restricted-sumset
steps cite Lev / Freiman–Low–Pitman, not Davis §4. Davis §4 is not
cited for anything in this file.

## Theorem (full boundary exclusion; not needed for Claim C)

This file proves a strictly stronger statement than Claim C. Claim C
(unconditional-in-`e` `12h≥5q−27`, still conditional on safe `A`,
`|A|≥q+2`, `q≥23`; `A=H` is safe with `h=0`) already follows without
any finite check via [`claim-c-direct.md`](claim-c-direct.md), and the
finite constant is sharpened to `12h≥5q−12` under the same qualifiers
in [`sharper-finite-bound.md`](sharper-finite-bound.md); the finite
stages below are load-bearing only for full exclusion here. Nothing in
this file is needed for Claim C or for the sharper bound.

Notation as in [`corrected-proof.md`](corrected-proof.md) and
[`dichotomy-5-12.md`](dichotomy-5-12.md):
`q = ceil(m/3) ≥ 23`, `H = [floor(2m/3), m]`, `A ⊆ {1,…,m}` safe (no
subset sums to `2m`), `|A| ≥ q+2`, `h = |H∖A|`, `e = 5h−2q`, and `w`
the number of entries of `X = A∩[1,q]` exceeding `h`. Then

in fact `e≥1` always (full exclusion, §1–2), which implies
`12h ≥ 5q − 27` (and `12h ≥ 5q − 9` if `w ≥ 2`). Classification of
full exclusion only: **COMPUTATIONALLY VERIFIED** (analytic reductions in
§§0–2 below plus exact finite stages; computer-assisted). It is
**not** a purely analytic proof and **not** Lean-formalized.
Claim C itself is PROVEN modulo Lev/FLP + Claim A with analytic
boundary step and needs none of the finite stages below; only
the `5h > 2q−3` bound (Claim A) is **FORMALLY VERIFIED**
([`../lean/README.md`](../lean/README.md)); Claims B and C are not
in Lean. Checker code and expected outputs:
[`../verification/README.md`](../verification/README.md) and
[`../verification/boundary-results.md`](../verification/boundary-results.md).
The full all-even conjecture and originality remain **UNRESOLVED**.

## Assembly

`e` is an integer. The corrected proof gives `5h > 2q−3`, i.e.
`e ≥ −2`. Claim B ([`claim-b-supplement.md`](claim-b-supplement.md),
**PROVEN** modulo Lev/FLP) gives `12h ≥ 5q−27` whenever `e > 0`
(`5q−9` if `w ≥ 2`). Sections 1–2 exclude the remaining boundary
`e ∈ {−2,−1,0}` for every `w` (`w ≥ 2` and `w ≤ 1` exhaust the
nonnegative integer `w`). Hence `e ≥ 1` always. This is stronger
than Claim C needs: [`claim-c-direct.md`](claim-c-direct.md) obtains
the unconditional-in-`e` bound by an analytic boundary step
(modulo Claim B + Claim A; still conditional on safe `A`, `|A|≥q+2`,
`q≥23`)
without excluding small-`h` boundary parameters, which already
satisfy `12h≥5q−27`.

The analytic reductions are proved in full below (§0 inputs and
filter, §1 `w≥2`, §2 `w≤1`); no step depends on a report outside
this repository. Inputs proved in other repository files are
restated exactly with pointers to the section containing the proof.

## 0. Notation, inputs at the boundary, and the exact filter

Write `m=3q−r`, `r∈{0,1,2}`, `c=2q−r`, `H=[c,m]`, `|H|=q+1`,
`X=A∩[1,q]`, `a=|X|`, `E=A∩[1,c−1]` (so `X⊆E`), `ΣV` for subset
sums of `V` including `0`. Split `X` into `p` small entries
`P` (`≤h`, total `σ`, `T=p(p+1)/2`) and `w=a−p` large entries
`l_1<…<l_w` in `(h,q]`. Assume throughout §§0–2 that
`e=5h−2q∈{−2,−1,0}`. Then `2q=5h−e`, `q≥23` forces `h≥9`
(smallest case `e=−1,h=9,q=23`), `h−e` is even,
`q−2h=(h−e)/2≥5` (so `2h≤q−5<q`), and `2q−2h=3h−e`.

Inputs, each proved in the repository file cited and checked to
need neither `e>0` nor `5h≤2q−3`:

- **Equation (1)** ([`corrected-proof.md`](corrected-proof.md) §2;
  [`claim-b-supplement.md`](claim-b-supplement.md) §2): a subset
  sum `z∈[0,2q]` of `E` satisfies `z≤2h` or `z≥2q−2h=3h−e`.
  In particular every large entry satisfies `l_i≤2h` (the
  alternative `l_i≥3h−e>q` is impossible, since
  `3h−e−q=(h−e)/2>0`), every `z∈ΣX` with `z≤q` satisfies
  `z≤2h`, and if `w≥2` then `l_1+l_2>2h`, `l_1+l_2≤4h<2q`, so
  `l_1+l_2≥3h−e` and hence
  `l_i≥q−h+1` for `i≥2` (from `2l_i>l_1+l_i≥2q−2h`).
- **Equation (2)** (supplement §3, whose proof uses only
  `z≤q−2` and (1); independently re-derived as (2′) in
  [`claim-c-direct.md`](claim-c-direct.md) §3): for `z∈ΣX`,
  `z≤2h` (hence `z≤q−5`), writing
  `Y(z)=A∩[q+1,q−r+z+1]`,
  ```
  ceil(z/2)+1−a ≤ |Y(z)| ≤ max(0, z−h+e+3),
  ```
  and if `Y(z)` is nonempty then `Y(z)⊆E` and
  `Y(z)⊆[2q−2h, z+2h+2]`. The lower bound includes the endpoint
  edge `(r,z)∈{(1,0),(2,0),(2,1)}`; the upper bound is pair-hole
  counting. No vanishing at `z≤h` is claimed (the upper bound
  there is `≤e+3∈{1,2,3}`).
- **Lemma G2** (supplement §5): `z∈ΣX`, `z≤2h`, `z>2a−2`
  implies `z≥2h−2e−4−2a`. (From (2): the lower bound is then
  `≥1`, so the upper bound is not the `max` with `0`, and
  `z−h+e+3≥z/2+1−a` rearranges to the claim.)
- **Gap bound** (supplement §5): for `p≥1`, consecutive subset
  sums of `P` differ by at most `G≤h−p+1`; more precisely every
  gap is at most `G_0=max_i(x_i−S_{i−1})` for
  `P={x_1<…<x_p}`, `S_i=x_1+…+x_i`, `S_0=0`, and
  `x_i≤h−p+i`, `S_{i−1}≥i(i−1)/2` give `G_0≤h−p+1`.
  Also `|ΣP|≥T+1` and `σ≥T` (supplement §2), and
  `|U+V|≥|U|+|V|−1` for nonempty finite integer sets `U,V`.
- **Crossing 1** (supplement §5): if `σ>2h` then `p≤e+1`.
  (The smallest subset sum `v` of `P` exceeding `2h` and the
  previous one `u≤2h` differ by `≤h−p+1`; by (1) applied to
  `v∈ΣE`, `v−u≥2q−4h` whether `v≤2q` or `v>2q`; hence
  `h−p+1≥2q−4h`, i.e. `p≤5h−2q+1=e+1`.)
  **Corollary: `σ≤2h` at the boundary.** Otherwise Crossing 1
  gives `p≤e+1≤1`, but `p=0` gives `σ=0` and `p=1` gives
  `σ≤h<2h`, contradiction. ∎
- **Crossing 2** (supplement §5): if `p≥1` and `σ>2a−2` then
  `3p+4w≥h−2e−3`. (Gap jump over the G2 interval
  `(2a−2,2h−2e−4−2a)`. Here `v≤σ≤2h≤q−5`, so the
  supplement’s `v≥q−1` edge does not occur.)
- **Lemma T4** (supplement §4): let `Y⊆A` with `q<min Y`,
  `Y⊆E`, `k=|Y|≥2`, and let `B` be nonempty with `B⊆ΣX`,
  `B⊆[b_0,2h]`. With `U=2∧Y` (sums of two distinct elements),
  `S=U+B`, `N_0=2k+|B|−4`, `τ=|S∩[m,m+q]|`,
  ```
  h ≥ τ ≥ N_0 − max(0,m−min S) − max(0,max S−(m+q)).    (T4)
  ```
  If additionally `Y⊆[2q−2h,4h+2]`, the two loss terms are at
  most `max(0,4h−q−r−b_0)` (below window) and
  `max(0,2e+3+r)` (above window), using
  `min S≥2(2q−2h)+b_0` and `max S≤(4h+2)+(4h+1)+2h=10h+3`.
  In the **ideal window** `b_0≥4h−q` the below term is `0`.

**Filter lemma (exact necessary conditions).** From a safe `A`
with `|A|≥q+2` choose `A'⊆A` with `|A'|=q+2` containing `A∩H`:
this is possible since `|A∩H|=q+1−h`, so `h+1` further elements
are needed and `|A∖H|=|A|−(q+1−h)≥h+1`. Then `A'` is safe
(subset of a safe set) with the same `h`, and
`C=A'∖H` has `|C|=h+1`, `C⊆[1,c−1]`. This `C` satisfies:

(i) `ΣC ∩ [2h+1, 2q−2h−1] = ∅` — by (1) applied to `A'`
(same `h`), since `C⊆E'=A'∩[1,c−1]` and every integer in the
interval is `<2q`, strictly between `2h` and `2q−2h`.

(ii) `2m ∉ ΣC` — safety of `A'`.

(iii) `|ΣC ∩ [m,m+q]| ≤ h` — each `t=m+d` in the intersection,
`d∈[0,q]`, forces `m−d∉A'` (else that element of `H`, disjoint
from `C`, together with a `C`-subset summing to `t` sums to
`2m`); so `d` is a hole, and distinct `t` give distinct holes.

(iv) `|ΣC ∩ [1,2q−1]| ≤ 2h` — let `D={d∈[0,q]:m−d∈A'}` be the
present offsets, `|D|=q+1−h≥2` (since `2h<q`). The pair sums
`d_i+d_j` (`i<j`) of distinct present offsets number at least
`2|D|−3=2q−2h−1` distinct values (chain
`d_1+d_2<…<d_1+d_n<d_2+d_n<…<d_{n−1}+d_n` for
`D={d_1<…<d_n}`), all in `[1,2q−1]` (minimum at least `0+1`,
maximum at most `(q−1)+q`). None of them lies in `ΣC`: if
`d_i+d_j∈ΣC`, a `C`-subset plus the two present `H`-elements
`m−d_i`, `m−d_j` (disjoint from `C`) would sum to
`(d_i+d_j)+(m−d_i)+(m−d_j)=2m`. The universe `[1,2q−1]` has
`2q−1` integers, so
`|ΣC∩[1,2q−1]|≤(2q−1)−(2q−2h−1)=2h`. ∎

All four conditions are monotone in `C` (enlarging `C` enlarges
`ΣC`), so depth-first enumeration with pruning on partial
choices is sound and complete for these conditions: every
`|C|=h+1` subset of the candidates is visited unless a monotone
condition already fails on a partial choice. Zero survivors for
a given `(m,h)` therefore excludes every safe `A` with
`|A|≥q+2` and that `(m,h)`, for every `w`. Survivors would not
be examples; the conditions are necessary, not sufficient. No
node cap or timeout is used as an exclusion (a capped run would
be **UNRESOLVED**, not an exclusion).

## 1. Case `w ≥ 2` — analytic reduction to 18 finite cases

**No jump.** Put `β=2h−l_2`. If a small entry `x>β`, then
`l_2+x∈(2h,3h]` (using `x≤h`, `l_2≤2h`) is a subset sum of
`E` with `l_2+x≤3h<2q`. For `e<0`, `3h<3h−e`, contradicting
(1). For `e=0`, (1) forces `l_2+x=3h`, with `x≤h`, `l_2≤2h`,
so `x=h`, `l_2=2h`; but then `l_1∈(h,2h)` gives
`l_1+x∈(2h,3h)`, again contradicting (1). Hence every small
entry is `≤β≤2h−(q−h+1)=3h−q−1=(h+e)/2−1`.

**Small total `σ≤2h−l_w`.** Otherwise the first prefix sum `P'`
of the sorted small entries exceeding `2h−l_w` (previous prefix
`≤2h−l_w`, step `≤β`) gives a subset sum
`l_w+P'∈(2h,2h+β]`, and `2h+β<3h−e` since
`β≤(h+e)/2−1<h−e` (as `e≤0<h`), contradicting (1).

**The sets `B`, `s`, `Y`, and the excess `ν≥0`.** Let
`B={l_i+t : i≥2, t∈ΣP}`. Then `B⊆[q−h+1,2h]` (lower bound
`l_2≥q−h+1`; upper bound `l_w+σ≤2h`), `B⊆ΣX`, `B` is nonempty,
and `|B|≥w+T−1` by the chain bound from `|{l_2,…,l_w}|=w−1`
and `|ΣP|≥T+1`. Let `s` be the greatest subset sum of `X` with
`s≤q`. Subsets with at least two large entries sum to at least
`l_1+l_2≥3h−e>q`; subsets with at most one large entry sum to
at most `l_w+σ≤2h<q`, with equality attained. Hence
**`s=l_w+σ` exactly**, `s≤2h≤q−5`, and `max B=s`. Let
`Y=Y(s)`, `k=|Y|`; by (2), `k≥ceil(s/2)+1−a`. Write
`γ−=l_2−(q−h+1)≥0`, `δσ=σ−T≥0`, `N_0=2k+|B|−4`. Then

```
N_0 ≥ s+2−2a+w+T−5
    ≥ q−h−4 + γ− + δσ + p(p−1)  =:  q−h−4+ν,   ν ≥ 0,
```

using `2k≥s+2−2a`, `|B|≥w+T−1`,
`s=l_w+σ≥(q−h+1+γ−+w−2)+(T+δσ)` (since `l_w≥l_2+w−2`), and
`a=p+w`. Also `|B|≤3h−q` (the interval `[q−h+1,2h]` has
`3h−q` integers), so
`2k=N_0−|B|+4≥(q−h−4+ν)−(3h−q)+4=2q−4h+ν`, i.e.
`k≥q−2h≥5`. In particular `Y` is nonempty, so by (2)
`Y⊆E`, `Y⊆[2q−2h,s+2h+2]`, and `q<min Y`; T4 applies.

**T4 with exact overflow.** `B` lies in the ideal window
`[4h−q,2h]` since `(q−h+1)−(4h−q)=1−e≥1`. For
`S=(2∧Y)+B`, T4 gives `h≥|S∩[m,m+q]|≥N_0−below−above`, where
`min S≥2(2q−2h)+1+(q−h+1)=5q−5h+2` (two distinct smallest
`Y`-elements), so `min S−m≥2−e+r≥2` and `below=0`; and
`max S≤(s+2h+2)+(s+2h+1)+s=3s+4h+3` (two distinct largest
`Y`-elements, `max B=s`), so

```
above ≤ max(0, 3s+4h+3−(4q−r)) = max(0, 3(s−2h)+2e+r+3).
```

Therefore `h≥q−h−4+ν−above`, i.e.

```
(h−e)/2 = q−2h ≤ 4 − ν + above.        (*)
```

**Case split on `e`.**

- **`e=−2`** (`h` even, `h≥10`): `above≤max(0,3(s−2h)+r−1)≤1`
  since `s≤2h`, `r≤2`. Then (*) gives
  `(h+2)/2≤5−ν≤5`, so `h≤8`, contradiction.
  **PROVEN** impossible, analytic, no computation. (This subcase only;
  full exclusion remains COMPUTATIONALLY VERIFIED, purely analytic form
  UNRESOLVED.)
- **`e=−1`** (`h` odd, `h≥9`, `q=(5h+1)/2`):
  `above≤max(0,3(s−2h)+r+1)`. If `s≤2h−1`, `above=0` and (*)
  gives `(h+1)/2≤4−ν≤4`, `h≤7`, contradiction. So `s=2h`,
  `above≤r+1`, and `h≤9+2r−2ν≤9+2r`. With `h` odd:
  `h=9` (`q=23`, any `r`), `h=11` (`q=28`, `r≥1`),
  `h=13` (`q=33`, `r=2`); i.e.
  `(q,h,r)∈{(23,9,0),(23,9,1),(23,9,2),(28,11,1),(28,11,2),(33,13,2)}`.
- **`e=0`** (`h` even, `h≥10`, `q=5h/2`):
  `above≤max(0,3(s−2h)+r+3)`. If `s≤2h−2`, `above=0`,
  `h/2≤4−ν≤4`, contradiction. If `s=2h−1`, `above≤r`,
  `h≤8+2r−2ν`. If `s=2h`, `above≤r+3`, `h≤14+2r−2ν`.
  The union over both subcases (using `ν≥0`) is
  `h=10,12,14` with any `r∈{0,1,2}`; `h=16` with `r∈{1,2}`;
  `h=18` with `r=2`.

The analytic argument alone leaves exactly 18 `(m,h)` pairs
(`m=3q−r`): `e=−1`: `(69,9),(68,9),(67,9),(83,11),(82,11),(97,13)`;
`e=0`: `(75,10),(74,10),(73,10),(90,12),(89,12),(88,12),(105,14),
(104,14),(103,14),(119,16),(118,16),(133,18)`. It does not
exclude them; the filter lemma does, computationally.

**Finite stage.** `../verification/checkers/boundary_filter.cpp`
enumerates every `|C|=h+1` subset of candidates
`[1,c−1]∖[2h+1,2q−2h−1]` (singletons already excluded by
condition (i)) by choose-next combination DFS with the four
monotone conditions as pruning tests, subset sums in exact
bitmask arithmetic. Result: **zero survivors in all 18 cases**,
28,842,144 DFS nodes total, largest case `(133,18)`:
11,923,559 nodes, no cap approached.
`../verification/checkers/boundary_verify2.cpp` is an independent
second implementation (include/exclude recursion over descending
candidates, `std::bitset` state, different traversal and state
code) and recomputes **zero survivors in all 18 cases**
(largest `(133,18)`: 558,605,272 nodes). Rerun commands and
expected outputs: [`../verification/boundary-results.md`](../verification/boundary-results.md).
So `w≥2` boundary exclusion is **COMPUTATIONALLY VERIFIED**
(computer-assisted; `e=−2` analytic). The computation in fact
excludes these `(m,h)` for every `w`, by the filter lemma.

## 2. Case `w ≤ 1` — analytic reduction, finite remainder

Recall `σ≤2h` (§0 corollary).

**Case `w=0`: reduction to `h≤24`, `p≤7`.** Here `a=p`, `X=P`.

- `p=0`: (2) at `z=0` gives `1≤max(0,e−h+3)=0` (`h≥9`),
  contradiction.
- `p≥1`: `σ≥T>2p−2=2a−2`, so Crossing 2 gives
  `3p≥h−2e−3`. **(I)**
  - `p≤7`: (I) gives `h≤3p+2e+3≤24`. Finite remainder.
  - `p≥8`: gap argument. The smallest subset sum `v>2p−2`
    exists (`σ>2p−2`), the previous subset sum `u` satisfies
    `u≤2p−2`, and `v≤σ≤2h≤q−2`, so G2 gives
    `v≥2h−2e−4−2p` and the gap `v−u≥2h−2e−2−4p`. But the
    excess gap bound `G≤1+σ−T≤1+2h−T` holds: indeed
    `G≤G_0=max_i(x_i−S_{i−1})` and
    `1+σ−T−(x_i−S_{i−1})
    =1+Σ_{j<i}(2x_j−j)−i+Σ_{j>i}(x_j−j)
    ≥1+i(i−1)/2−i≥0` using `x_j≥j`. Hence
    `2h−2e−2−4p≤1+2h−T`, i.e. `T≤4p+3+2e≤4p+3`. For
    `p≥8`, `T=p(p+1)/2>4p+3` (`p=8`: `36>35`, and
    `T−(4p+3)=(p²−7p−6)/2` is increasing for `p≥8`),
    contradiction. ∎

So `w=0` boundary needs only `h≤24`, `p≤7`, `σ≤2h`.

**Case `w=1`: reduction to `h≤22`, `p≤5`.** Let `x` be the
large entry; `x≤2h` by (1).

*Jump case impossible: `x+σ≤2h`.* If `e<0`: adding small
entries one at a time starting from `x≤2h`, each partial sum is
at most the previous partial sum (inductively `≤2h`) plus a
small entry (`≤h`), hence `≤3h<3h−e` and `≤2q`, so (1) forces
each partial sum `≤2h`; hence `x+σ≤2h`. For `e=0`, (1) excludes `2h<x+σ<3h`.
Still with `e=0`, suppose `x+σ≥3h`: every `t∈ΣP` has `x+t∉(2h,3h)` by (1), so
`t≤2h−x` or `t≥3h−x`; since `σ≥3h−x>0`, consecutive subset
sums of `P` jump a gap `≥h` (smallest `t≥3h−x` against the
previous subset sum, which is `≤2h−x`), but `G≤h−p+1`, so
`p≤1` (and `p≥1`, else `x≥3h>2h`). Then `σ≤h`,
`x+σ≤3h`, forcing `x=2h`, `P={h}`; (2) at `z=h`, `a=2` gives
`ceil(h/2)−1≤max(0,e+3)=3`, i.e. `h≤8`, contradicting
`h≥10` at `e=0`, `q≥23`. Hence **`x+σ≤2h` in all boundary
cases**. ∎

Then `σ≤2h−x<h`, so `T≤σ<h`, giving `p<h/2` (else
`T>p²/2≥h²/8≥h` for `h≥8`), i.e. `x>h>2p=2a−2`. G2 at `z=x`
(`x≤2h≤q−2`): `x≥2h−2e−6−2p`. Hence
`σ≤2h−x≤2e+6+2p` and `T≤σ` forces **`p≤5`**
(`p=6`: `21≤18+2e≤18`, false, and `T−(2p+6)` is increasing
for `p≥6`).

*`h>22` impossible via T4.* Take `s=x+σ≤2h`, `Y=Y(s)`,
`B={x+t:t∈ΣP}⊆ΣX∩[x,2h]`, `|B|≥T+1` (translate of `ΣP`).
Applicability: `s≤2h≤q−2`, so `Y⊆E` and
`Y⊆[2q−2h,s+2h+2]⊆[2q−2h,4h+2]` once `Y` is nonempty; and
`k≥ceil(s/2)+1−a=ceil(s/2)−p≥7` (`s≥x>h>22`, `p≤5`), so `Y`
is nonempty and `k≥2`. T4 with `b_0=x` and the §0 caps gives
`h≥2k+|B|−4−loss` with `2k≥s−2p≥x+T−2p` and
`x≥2h−2e−6−2p`, so

```
h ≤ 2e+9+4p−2T+loss,
loss ≤ max(0,6+2p−h/2) + 5
```

(below-window cap: `4h−q−r−x≤(3h+e)/2−(2h−2e−6−2p)
=6+2p+5e/2−h/2−r≤6+2p−h/2` since `e≤0`, `r≥0`;
above-window cap: `max(0,2e+3+r)≤5`). For `h≥23`, `e≤0`,
`p=0,…,5` the right side is at most
`14,16,16,15,13,9` respectively — all `<23≤h`, contradiction. ∎

So `w=1` boundary needs only `h≤22`, `p≤5`, `x+σ≤2h`.

**Finite remainder.** The parameter pairs are
`e∈{−2,−1,0}`, `h≤24`, `q=(5h−e)/2` integral, `q≥23`
(24 pairs: `e=−2`, `h` even, `10≤h≤24`; `e=−1`, `h` odd,
`9≤h≤23`; `e=0`, `h` even, `10≤h≤24`).
`../verification/checkers/check_boundary_w01.py` enumerates exactly
the remainders above — `w=0`: `P⊆[1,h]`, `p≤7`, `σ≤2h`;
`w=1` (`h≤22`): `P⊆[1,h]`, `p≤5`, `x∈(h,2h]`, `x+σ≤2h` —
under three necessary-condition stages:

1. **Equation (2) at every `z∈ΣX`** (all `z≤2h<q`):
   `ceil(z/2)+1−a≤max(0,z−h+e+3)`. Necessary by (2).
2. **T4 ideal window:** `s=sum(X)≤2h`,
   `B=ΣX∩[4h−q,2h]`, `k_min=ceil(s/2)+1−a≤k`. If `k_min≥2`
   and `B≠∅`, then `k≥2`, `Y(s)` is nonempty with
   `Y(s)⊆E`, `Y(s)⊆[2q−2h,4h+2]`, and T4 in the ideal window
   gives `h≥2k+|B|−4−max(0,2e+3+r)` for the actual `r`, hence
   `h≥2k_min+|B|−4−max(0,2e+3+r)`; the checker keeps a
   candidate if this holds for some `r∈{0,1,2}` (the actual
   `r` is not fixed at this stage), which is conservative.
   If `k_min<2` or `B=∅`, these data do not certify the hypotheses
   needed to prune with T4, so the candidate passes through — no silent assumption.
3. **C-filter:** write `C=A∖H`, `X=C∩[1,q]`, middle part
   `M=C∩(q,c)`. Since `|A|=|C|+q+1−h≥q+2`, `|C|≥h+1`; since
   `a≤7<h+1` (`h≥9`), deleting middle elements only reaches
   `C'⊆C` with `|C'|=h+1` and the same `X` (possible since
   `|M|=|C|−a≥h+1−a`), and `(A∩H)∪C'` is safe with the same
   `h`. By the filter lemma `C'` satisfies conditions
   (i)–(iv). The checker enumerates `M'⊆(q,c)` with
   `|X∪M'|=h+1`, middle candidates excluding the condition-(i)
   singleton interval `[2h+1,2q−2h−1]`, by DFS with monotone
   pruning (enlarging `C'` enlarges `ΣC'`), subset sums as
   bitmasks capped at `2m` (all four conditions involve only
   sums `≤2m`), for each `r∈{0,1,2}`.

Result: stage 1+2 survivors occur only at
`(e,h)∈{(−1,9),(−1,11),(−1,13),(0,10),(0,12),(0,14),(0,16)}`
(e.g. `(0,10)` leaves 63 abstract `X` survivors, so stages 1–2
alone do not close the case and stage 3 is load-bearing), and
**stage 3 final survivors = 0 for every parameter pair and
every `r`** (970,322 DFS nodes total). Since every stage is
necessary, no safe `A` with `|A|≥q+2`, `e∈{−2,−1,0}`,
`q≥23`, `w≤1` exists. Rerun command and expected output:
[`../verification/boundary-results.md`](../verification/boundary-results.md).
So `w≤1` boundary exclusion is **COMPUTATIONALLY VERIFIED**
(computer-assisted). A purely analytic finish is
**UNRESOLVED**: abstract `X` survive the first two stages at
small `h`, so the filter stage is load-bearing.

## 3. What remains open

Purely analytic full boundary exclusion, Lean formalization of
Claims B/C and of the sharper `12h≥5q−12` bound, `4/9`, sharpness of
`5/12`, originality/prior-art closure, external (human) review, and
the full all-even conjecture:
**UNRESOLVED**.
