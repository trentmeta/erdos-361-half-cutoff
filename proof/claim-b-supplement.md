# Claim B supplement — self-contained proof of the dichotomy branch

This file is the proof of Claim B. The shorter
[`dichotomy-5-12.md`](dichotomy-5-12.md) is a summary and is **not**
standalone; the label below applies to that summary together with this
supplement. (An earlier compressed version of the summary, read alone,
asserted steps it did not contain; this supplement supplies every step
in full, including two corrections noted in §6: jump entries are
`≥h−e`, not `h−e+1`, and `e∈{1,2}` is handled via exact `γ−` cases.
Constants are unchanged.)

Labels (only): PROVEN, FORMALLY VERIFIED, COMPUTATIONALLY VERIFIED,
CONJECTURED, UNRESOLVED, REFUTED. Nothing here is peer-reviewed.

| Statement | Label |
|---|---|
| Claim B: safe `A`, `|A|≥q+2`, `q≥23, e>0 ⇒ 12h≥5q−27` | **PROVEN** modulo the cited Lev / Freiman–Low–Pitman theorems (§8), by the proof below |
| Branch safe `A`, `|A|≥q+2`, `q≥23, w≥2, e>0 ⇒ 12h≥5q−9` | **PROVEN** modulo the same citations (§§6–8) |
| Branch safe `A`, `|A|≥q+2`, `q≥23, w≤1, e>0 ⇒ 12h≥5q−27` | **PROVEN** (§5; no restricted-sum citation used) |
| Lev Theorem 1 / Freiman–Low–Pitman Theorem 1 as stated in §8 | **PROVEN** (classical; Lev primary checked; FLP cited directly from the original, Theorem 1, p. 165, primary-checked and linked in §8, `n≥3` restriction as used) |
| Claim B in Lean | **UNRESOLVED** (not formalized; Lean covers Claim A, `5h>2q−3`, only) |
| Boundary `e∈{−2,−1,0}` / unconditional-in-`e` bound | Claim C **PROVEN** modulo Lev/FLP + Claim A, boundary step analytic, not Lean ([`claim-c-direct.md`](claim-c-direct.md)); full exclusion **COMPUTATIONALLY VERIFIED**, separate, not needed for Claim C ([`boundary-exclusion.md`](boundary-exclusion.md)) |
| Originality / novelty / priority / first / strongest | **UNRESOLVED**, not claimed |

Attribution: respectful continuation of existing Erdős #361 research,
not competing with, correcting, or surpassing it; no collaboration or
endorsement implied. Cinna Davis's eventual exact formula (unreviewed,
no effective threshold; stronger eventually/asymptotically if correct)
and restricted-sum work including Section 4 are credited prominently,
generally. Davis §4 is **not** cited for the saturation step (§8),
equation (4)/Lemma T4 (§4), the jump window, `ν≥0` (§6), or the boundary step ([`claim-c-direct.md`](claim-c-direct.md)): §8 cites
Lev and Freiman–Low–Pitman, and §§4–7 are elementary. Davis §4 is an
exact-counting observation, not a `|2∧Y|` lower bound, so citing it
for §8 would be a miscitation. Zhuang–Li–Cai–Yang §15 Question 3
p. 56 (arXiv:2612.28414), Alon (1987), and Matijasevick
(arXiv:2611.17205) are credited for the asymptotic/exact-formula
context. AI systems assisted with auditing, computation,
formalization, and drafting (including this supplement).

Provenance of the steps (the proof below restates each step in full,
so no step depends on an unquoted report; agent numbers refer to
[`../verification/README.md`](../verification/README.md)): Lemma 1,
equation (1), gap lemma — [`corrected-proof.md`](corrected-proof.md)
§§1, 2, 7. Equation (2) at `e>0`, Lemma G2, crossings, `w≤1` —
Agent 13. Lemma T4 — Agent 1, verified with exact
hypotheses/constants by Agent 7a. `σ_G` lemma and `ν≥0` at `j=0` —
Agent 16; unified `ν≥0` including `j>0` — Agent 17 referee repair,
with the two corrections in §6. Slack/residue/saturation closure —
Agent 10, confirmed Agent 17. **Not used:** the `F>0`/Freiman `3k−4`
(Stanchescu) route (retired) and the assembly via `F>0`
(**REFUTED** as stated); the excess inequality (**REFUTED**
abstractly) is not used.

## 1. Setup and regime

Let `q=ceil(m/3)≥23`, `m=3q−r`, `r∈{0,1,2}`, `c=m−q=2q−r=floor(2m/3)`,
`H=[c,m]∩Z`, `|H|=q+1`. Let `A⊆{1,…,m}` be safe (no subset sums to
`2m`), `|A|≥q+2`, `h=|H∖A|`, `e=5h−2q`, `D=5q−12h`, so `2D=h−5e`.
`X=A∩[1,q]`, `a=|X|`, split into `p` small entries `≤h` (set `P`,
total `σ`) and `w=a−p` large entries `l_1<…<l_w` in `(h,q]`.
`E=A∩[1,c−1]`; `X⊆E` since `q≤c−1=2q−r−1` for `q≥3`.
`ΣV` is the set of subset sums of `V`, including `0`.
A hole is an index `d∈[0,q]` with `m−d∉A`; there are `h` holes.

Claim B is: `e>0 ⇒ D≤27`, with `D≤9` if `w≥2`. Assume `e>0` and
`D>0` (else `12h≥5q`, stronger than both). Then:

- `12h<5q`, so `h/q<5/12<1/2`, i.e. `2h<q`; and `2q<5h`.
- `e<h/5`: `5e=25h−10q<h ⟺ 12h<5q`. Hence `h>5e≥5`.
- `h≥11`: `5h=2q+e≥47` gives `h≥10`; `h=10` forces `e=50−2q>0` and
  `D=5q−120>0`, i.e. `24<q<25`, impossible.
- `q−2h=(h−e)/2` (since `h−e=2q−4h`), and `h−e>4h/5≥44/5`, so
  `q−2h≥5` (it is an integer). In particular `2h≤q−5`.
- No `(q,h)` with `q∈{23,24}`, `e>0`, `D>0` exists (`2q/5<h<5q/12`
  is empty there), so in fact `q≥25` in this regime; this is used
  only in §8's golden branch.

Every large entry satisfies `l_i≤2h` by equation (1) below
(`h<l_i≤q<2q−2h`). If `w≥2`, `l_1+l_2>2h` and `≤4h<2q`, so by (1)
`l_1+l_2≥2q−2h`; hence `2l_2>l_1+l_2≥2q−2h` and

```
l_i ≥ q−h+1   for i≥2.                                        (*)
```

## 2. Lemma 1 and equation (1) (unconditional inputs)

**Lemma 1 (central interval).** For any positive integer `u`, a safe
set contains at most `u+1` members in `[c−u+1,c+u]`.

*Proof* (corrected proof §1). Subtracting `c`, it suffices to show
`S⊆[1−u,u]` with no three distinct elements summing to `r` has
`|S|≤u+1`, since three such elements give three elements of `A`
summing to `3c+r=2m`. Reflection `x↦1−x` preserves `[1−u,u]` and
sends a triple sum `s` to `3−s`, exchanging `r=1,2`; assume
`r∈{0,1}`. If `r=0` and `0∈S`, at most one of each pair `±j`
(`1≤j≤u−1`) occurs, plus `0` and possibly `u`: at most `u+1`.
Otherwise let `P` be the positive elements of `S`; let `N` be the
absolute values of the negative elements if `r=0` (so `0∉S`), and
`N={1−x:x∈S,x≤0}` if `r=1`. Then `P⊆[1,u]`, `N⊆[1,u−1+r]`,
`|S|=|P|+|N|`. All-positive triples sum to more than `r` and
all-nonpositive triples to less than `r`, so the forbidden triples
are exactly the mixed ones: a sum of two distinct elements of `P`
is not in `N`, and a sum of two distinct elements of `N` minus `r`
is not in `P`. If either side is empty, `|S|≤u`. Else put
`α=min P`, `β=min N`. If `β>α`, translating `P∖{α}` by `+α` gives
a set disjoint from `N`, both inside `[α+1,∞)`, with at most
`α+1−r` translated values exceeding `u−1+r`; counting in
`[α+1,u−1+r]` gives `|N|+|P|−1−(α+1−r)≤u−1+r−α`, hence
`|P|+|N|≤u+1`. If `β≤α`, translating `N∖{β}` by `+(β−r)` gives a
set disjoint from `P`, inside `[β,∞)`, losing at most `β−1` values
above `u`; counting in `[β,u]` gives `|P|+|N|−1−(β−1)≤u−β+1`,
hence `|P|+|N|≤u+1`. ∎

**Lemma 2 / equation (1).** If `z∈[0,2q]` is a subset sum of `E`,
then `h≥ceil(min(z,2q−z)/2)`; consequently

```
z ≤ 2h   or   z ≥ 2q−2h.                                      (1)
```

*Proof* (corrected proof §2). For distinct `d,e∈[0,q]` with
`d+e=z`, at least one of `m−d,m−e` is omitted from `A`, else those
two elements together with an `E`-subset summing to `z` (disjoint
from `H`, since `E∩H=∅`) sum to `2m`. These pairs are pairwise
disjoint. Their number is `ceil(min(z,2q−z)/2)`: for `z≤q` the
pairs are `{0,z},{1,z−1},…` with the middle point excluded when
`z` is even, giving `ceil(z/2)`; for `z≥q` symmetrically
`ceil((2q−z)/2)`. Hence the bound. If `2h<z<2q−2h` then
`min(z,2q−z)>2h`, so its half-ceiling exceeds `h`, contradiction. ∎

Note (1) has no hypothesis on the sign of `e`. The forbidden
interval `(2h,2q−2h)` has width `2q−4h=h−e`.

Two elementary counting facts used repeatedly (corrected proof
§§4–5): for nonempty finite integer sets `U,B`,
`|U+B|≥|U|+|B|−1` (increasing chain
`u_1+b_1<…<u_i+b_1<u_i+b_2<…<u_i+b_j`); and if `G` is a set of `g`
distinct positive integers then `|ΣG|≥T_g+1` where
`T_g=g(g+1)/2` (adjoining the `i`-th entry `x_i` to the previous
entries, with total `S_{i−1}`, adds the `i` sums `x_i+S_{i−1}` and
`x_i+S_{i−1}−x_j` for `j<i`, all `>S_{i−1}`, hence new). Also `sum(G)≥T_g`.

## 3. Equation (2) in the regime `e>0, D>0`

For `z∈ΣX` write `Y(z)=A∩[q+1,q−r+z+1]` (possibly empty).

**Equation (2).** For `z∈ΣX` with `z≤q−2`,

```
ceil(z/2)+1−a ≤ |Y(z)| ≤ max(0, z+4h−2q+3),                   (2)
```

and if `Y(z)` is nonempty then `Y(z)⊆E` and
`Y(z)⊆[2q−2h, z+2h+2]`.

This is the point where the packaged dichotomy imported (2) from
the corrected proof, whose §3 assumes `5h≤2q−3` (`e≤−3`). The proof
below (Agent 13 §2; cf. Agent 7a §2) uses no sign hypothesis on
`e`; it retains the geometric constraints `2h<q` and `2h≤q−5` in this regime. Two things from the corrected proof do **not** carry over and
are not used: the right side of (2) vanishing for `z≤h` (that used
`5h−2q+3≤0`), and the untruncated equation (4) window inclusion
(that used `10h+3≤4q−3 ⟺ 5h≤2q−3`); §4 replaces the latter.

*Proof.* By (1), `z≤2h` (the alternative `z≥2q−2h>q` is impossible
since `z≤q−2`); in fact every `z∈ΣX` with `z≤q` satisfies
`z≤2h≤q−5`, so the edge `z=q−1` never occurs for subset sums
`≤q` in this regime. Let `t` count holes in `[0,z]`; Lemma 2's
pairs for `z` lie inside `[0,z]` (as `z≤q`), so `t≥ceil(z/2)`.
Apply Lemma 1 with `u=q−z−1≥1`. The central interval is
`[c−u+1,c+u]=[q−r+z+2,m−z−1]`. Above it lie exactly the chosen
points `m−d` for `d≤z`, numbering `z+1−t`. Inside it lie at most
`q−z` chosen points. Since `|A|≥q+2`, at least
`(q+2)−(z+1−t)−(q−z)=t+1` chosen points are `≤q−r+z+1`.

Lower bound, endpoint edge explicit: if `q−r+z+1>q`, those `t+1`
points split into points in `[1,q]` (at most `a`) and points in
`Y(z)`, so `|Y(z)|≥t+1−a≥ceil(z/2)+1−a`. If `q−r+z+1≤q` (exactly
`(r,z)∈{(1,0),(2,0),(2,1)}`), then `Y(z)=∅` and the `t+1` points
all lie in `[1,q]`, i.e. in `X`, so `t+1≤a` and
`ceil(z/2)+1−a≤t+1−a≤0=|Y(z)|`.

Upper bound: if `Y(z)=∅` there is nothing to show. Else each
`y∈Y(z)` lies in `E`, since `y≤q−r+z+1≤2q−r−1=c−1` using
`z≤q−2`; satisfies `q<y<2q`, hence `y≥2q−2h` by (1) as `y>q>2h`.
Pairs of distinct indices in `[z+1,q]` summing to `y`: since
`y≤q−r+z+1≤q+z+1`, the smaller index ranges over
`[z+1,floor((y−1)/2)]`, so their number is
`max(0,ceil((y−2z−2)/2))`. Each such pair needs a hole in
`[z+1,q]` (Lemma 2 argument applied to the subset sum `y` of
`E`), and only `h−t` holes lie there. If `y>2z+2` then
`ceil((y−2z−2)/2)≤h−t≤h−z/2`, so `y≤z+2h+2`; if `y≤2z+2` then
`y≤z+2h+2` since `z≤2h`. Thus `Y(z)⊆[2q−2h,z+2h+2]`, an interval
of `z+4h−2q+3` integers, giving the right side of (2). ∎

Let `s` be the greatest element of `ΣX` with `s≤q` (exists,
`0∈ΣX`). Then `s≤2h≤q−5`, `Y:=Y(s)` satisfies `Y⊆E`,
`q<min Y` if nonempty, and `Y⊆[2q−2h,s+2h+2]⊆[2q−2h,4h+2]`.

## 4. Lemma T4 (truncated equation (4))

**Lemma T4** (Agent 1; exact hypotheses Agent 7a §1). Let `Y⊆A`
with `q<min Y` and `Y⊆E`, `k=|Y|≥2`. Let `B` be nonempty with
`B⊆ΣX`, and let `b_0` be an integer with `B⊆[b_0,2h]` (every use
below names its `b_0`). Put `U=2∧Y` (sums of two distinct
elements of `Y`), `S=U+B`, `N_0=2k+|B|−4`,
`extra=|S|−N_0≥0`, `τ=|S∩[m,m+q]|`. Then

```
h ≥ τ ≥ N_0 + extra − max(0,m−min S) − max(0,max S−(m+q))     (T4)
      ≥ N_0 − max(0,m−min S) − max(0,max S−(m+q)).
```

(The `extra` form is what §7 uses, with `Λ` for the two caps
combined; it is part of the statement, not only of the proof.)

*Proof.* Each `t∈S` is a subset sum of `E` disjoint from `H`: the
`X`-subset summing to the `B`-summand lies in `[1,q]`, disjoint
from the two distinct `Y`-elements (`>q`). For `t∈S∩[m,m+q]` the
complement `2m−t∈[m−q,m]=[2q−r,m]=H`; if `2m−t∈A` it is disjoint
from the `E`-subset summing to `t`, giving a subset summing to
`2m`, contradicting safety. Distinct `t` give distinct
complements, so `h≥τ`. Next `|U|≥2k−3`: with `Y` sorted, the sums
of the least element with each other element (`k−1` sums, all
`≤` least+largest) and of the largest with each interior element
(`k−2` sums, all `>` least+largest) are distinct. With
`|U+B|≥|U|+|B|−1`, `|S|≥N_0`, i.e. `extra≥0` and
`|S|=N_0+extra`. Finally
`τ=|S|−|S<m|−|S>m+q|`, and distinct integers `<m` number at most
`max(0,m−min S)`, distinct integers `>m+q` at most
`max(0,max S−(m+q))`. ∎

Range caps when additionally `Y⊆[2q−2h,4h+2]` (Agent 7a §§1,3):
`min S≥2(2q−2h)+b_0`, `max S≤(4h+2)+(4h+1)+2h=10h+3` (two distinct
largest `Y`-elements), `m=3q−r`, `m+q=4q−r`. Hence

- below-window cap `≤max(0,4h−q−r−b_0)`;
- above-window cap `≤max(0,10h−4q+3+r)=max(0,2e+3+r)`.

**Ideal window.** If `B⊆[4h−q,2h]` then the below cap is
`max(0,−r)=0` and the total loss is `≤2e+3+r≤2e+5`, i.e.
`h≥τ≥N_0−2e−5`. (Agent 1's actual-range loss `≤3e+2` is REFUTED
at exact-constant level, Agent 7a §3; it is not used here. The
sharper slack-dependent loss for the actual range
`B⊆[q−h+1,2h]` is derived in §7.)

## 5. Case `w≤1`: `D≤27`

**Lemma G2** (Agent 13 §2). If `z∈ΣX`, `z≤q−2`, `z>2a−2`, then
`z≥2h−2e−4−2a`. Equivalently no subset sum of `X` that is `≤q−2`
lies in `(2a−2,2h−2e−4−2a)`.

*Proof.* `z>2a−2` gives `z≥2a−1`, so the lower bound in (2) is
`ceil(z/2)+1−a≥1`; hence the upper bound in (2) is not the `max`
with `0` (empty-`Y(z)` case included: then the lower bound would
be `≤0`), and `z+4h−2q+3≥z/2+1−a`, i.e.
`z≥4q−8h−4−2a=2h−2e−4−2a` using `4q−8h=2h−2e`. ∎

**Gap bound.** For `p≥1`, consecutive subset sums of the small
entries `P={x_1<…<x_p}` differ by at most `G≤h−p+1`.

*Proof.* Gap lemma (corrected proof §7): every gap is at most
`G_0:=max_i(x_i−S_{i−1})`, `S_i=x_1+…+x_i`, `S_0=0`. Indeed the
intervals `[v,v+G_0]` over subset sums `v` of the first `i`
entries cover `[0,S_i+G_0]`, by induction: true for `i=0`; the
step covers `[0,S_{i−1}+G_0]` and `[x_i,S_i+G_0]`, which overlap
or touch since `x_i≤S_{i−1}+G_0`. If consecutive subset sums
`u<v` had `v−u>G_0`, choosing `ε` with `0<ε<v−u−G_0`, the point
`u+G_0+ε` is covered by some `[t,t+G_0]`, giving a subset sum
`u<t<v`, contradiction. Now `x_i≤h−p+i` (`p−i` distinct entries
lie in `(x_i,h]`) and `S_{i−1}≥i(i−1)/2` (distinct positive
entries, `x_j≥j`), so
`x_i−S_{i−1}≤h−p+i−i(i−1)/2≤h−p+1`, since
`i−i(i−1)/2≤1⟺(i−1)(i−2)≥0`. ∎

**Crossing 1.** If `σ>2h` then `p≤e+1`.

*Proof* (Agent 13 §3). Then `p≥1`. Let `v` be the smallest subset
sum of `P` exceeding `2h`, `u≤2h` the previous subset sum;
`v−u≤h−p+1`. But `v∈ΣE`: if `v≤2q`, (1) gives `v≥2q−2h`, so
`v−u≥2q−4h`; if `v>2q`, `v−u>2q−2h≥2q−4h`. Hence
`h−p+1≥2q−4h`, i.e. `p≤5h−2q+1=e+1`. ∎

**Crossing 2.** If `p≥1` and `σ>2a−2` then `3p+4w≥h−2e−3`.

*Proof* (Agent 13 §3; this handles the gap that the
crossing sum need not satisfy `v≤q−2`). Let `v` be the smallest
subset sum of `P` exceeding `2a−2`, `u≤2a−2` the previous one;
`v−u≤h−p+1`. If `v≥q−1`, then
`v−u≥q−1−(2a−2)`, which exceeds `2h−2e−2−4a` by
`q−2h+2e+3+2a>0`. If `v≤q−2`, Lemma G2 (`v∈ΣX`, `v>2a−2`) gives
`v≥2h−2e−4−2a`, so `v−u≥2h−2e−2−4a`. Either way, if
`2h−2e−2−4a>0` then
`h−p+1≥2h−2e−2−4a=2h−2e−2−4p−4w`, i.e. `3p+4w≥h−2e−3`. If
instead `2h−2e−2−4a≤0`, then
`h−2e−3≤2a−e−2=2p+2w−e−2≤3p+4w` directly. ∎

Note `h−2e=(3h+4D)/5` (directly: `3h+4D=3h+20q−48h=20q−45h`
and `5(h−2e)=5h−10(5h−2q)=20q−45h`). Also `σ≥T=p(p+1)/2`, so `σ≤2h` implies
`p(p+1)≤4h`, `p<2√h`.

**Subcase `w=0`** (`a=p`). If `p=0`, (2) at `z=0` gives
`1≤|Y(0)|≤max(0,4h−2q+3)=max(0,e−h+3)`, so `e≥h−2` and
`2D=h−5e≤10−4h≤10`, `D≤5`. (This supplies the packaged text's
underived "`p=0` gives `D≤5`".) If `p≥1`, then
`σ≥T>2p−2=2a−2` (since `T−(2p−2)=(p²−3p+4)/2>0`; so the
flagged subcase `σ≤2a−2` is vacuous for `p≥1`), and
Crossing 2 gives `3p≥h−2e−3`. If `σ>2h`, Crossing 1 gives
`p≤e+1`, so `h−2e−3≤3e+3`, `h−5e≤6`, `D≤3`. If `σ≤2h`, then
`p<2√h` and `(3h+4D)/5−3≤3p<6√h`, so
`4D<30√h+15−3h≤90` (since `3h−30√h+75=3(√h−5)²≥0`), `D≤22`.
Hence `w=0 ⇒ D≤22`, i.e. `12h≥5q−22`. ∎

**Subcase `w=1`, `p≥4`** (`a=p+1`, large entry `x∈(h,2h]`).
`σ≥T>2p=2a−2` since `p>3`, so Crossing 2 gives `3p≥h−2e−7`.
If `σ>2h`, `p≤e+1` gives `h−5e≤10`, `D≤5`. If `σ≤2h`,
`p<2√h` and `(3h+4D)/5−7≤3p<6√h` gives
`4D<30√h+35−3h≤110` (since `3h−30√h+75≥0`), `D≤27`.
**This AM–GM step is where the constant `−27` comes from**; it is
not slack removable from this chain alone (no sharpness claimed). ∎

**Subcase `w=1`, `p≤3`** (Agent 13 §5; the only `w≤1` use of T4).
If `D≤6+2p≤12` we are done; assume `D>6+2p`. If `h<14` then
`D<h/2<7` (as `2D=h−5e<h`), done; assume `h≥14`. The large entry
`x` satisfies `x>h≥14>2p=2a−2` and `x≤2h≤q−5<q−2`, so Lemma G2
at `z=x` gives `x≥2h−2e−4−2a=2h−2e−6−2p`. Moreover `x` lies in
the T4 ideal window: `x≤2h` and
`x−(4h−q)≥q−2h−2e−6−2p=D−6−2p>0`, using the identity
`q−2h−2e=5q−12h=D`. (No use is made of the corrected proof's
"large plus small subset `≤2h`", which is false at `e>0`.)
Take `B={x}⊆ΣX∩[4h−q,2h]`, `s` as in §3 (so `x≤s≤2h≤q−5`),
`Y=Y(s)`, `k=|Y|`. By §3, `Y⊆E`, `Y⊆[2q−2h,4h+2]`, and
`k≥ceil(s/2)+1−a≥ceil(x/2)−p≥h−e−3−2p≥2`
(using `e<h/5`, `p≤3`, `h≥14`: `h−e−3−2p>4h/5−9≥11/5`).
Lemma T4 ideal window with `N_0=2k+|B|−4=2k−3≥2h−2e−9−4p` gives
`h≥N_0−2e−5=2h−4e−4p−14`, i.e. `4e≥h−4p−14`. With `e=(h−2D)/5`
this is `8D≤70+20p−h≤130−h`; since `h>2D`, `10D<130`, `D<13`
(in particular `D≤16` as packaged). ∎

Hence `w≤1, e>0 ⇒ D≤27`, i.e. `12h≥5q−27`. **PROVEN** (no
restricted-sum citation). ∎

## 6. Case `w≥2`: the joint input `ν≥0`

Notation (Agents 10/12/16/17). `s,Y,k` as in §3;
`B=B_good={l_i+t≤2h:i≥2,t∈ΣP}` (nonempty: `l_2∈B` via `t=0`;
`min B=l_2`; `B⊆[q−h+1,2h]` by `(*)`; `B⊆ΣX`);
`N_0=2k+|B|−4`; `ν=N_0−(q−h−4)`. Split the small entries by `l_2`:
good `G={x∈P:x≤β}`, `β=2h−l_2`, jump `J=P∖G`; `g=|G|`, `j=|J|`,
`p=g+j`; `γ−=l_2−(q−h+1)≥0` by `(*)`. There is no middle: if
`x∈J` then `l_2+x>2h` and `l_2+x≤3h<2q`, so by (1)
`l_2+x≥2q−2h=3h−e`.

**Lemma (`σ_G≤2h−l_w`).** `sum(G)≤2h−l_w`. Hence
`B⊇L'+ΣG` where `L'={l_2,…,l_w}`, `|B|≥w−1+T_g`, `s≥l_w+σ_G`,
and

```
ν ≥ γ− + σ_G + T_g − 2g − 2j ≥ γ− + g(g−1) − 2j.             (ν)
```

*Proof* (Agent 16 §3 for `j=0`; unified form Agent 17 §3.2).
Prefix sums of `G` in increasing order start at `0` with
increments `≤β`. Claim `β<h−e=2q−4h`: if `j=0`,
`β=2h−l_2≤3h−q−1=(h+e)/2−1<h−e` (since `3e<h+2`, as `e<h/5`);
if `j>0`, a jump entry `x≤h` has `l_2+x≥2q−2h`, so
`l_2≥2q−3h` and `β≤5h−2q=e<h−e` (since `2e<h`). If
`σ_G>2h−l_w`, the first prefix sum `p'>2h−l_w` satisfies
`p'≤(2h−l_w)+β<2h−l_w+h−e=2q−2h−l_w`, so
`l_w+p'∈(2h,2q−2h)` is a subset sum of `X⊆E`, contradicting (1).
Hence `σ_G≤2h−l_w` (trivial if `G=∅`). Then every `t∈ΣG`
satisfies `t≤σ_G≤2h−l_w≤2h−l_i` for `i≥2`, so `l_i+t≤2h` and
`B⊇L'+ΣG`; `|B|≥|L'|+|ΣG|−1=(w−1)+(T_g+1)−1=w−1+T_g`.
Also `l_w+σ_G≤2h<q` is a subset sum of `X`, so `s≥l_w+σ_G`.
By (2) at `s≤q−5`, `k≥ceil(s/2)+1−a≥s/2+1−a`, `a=g+j+w`. Hence
`ν=2k+|B|−q+h≥s+2−2a+|B|−q+h`
`≥(l_w+σ_G)+2−2g−2j−2w+(w−1+T_g)−q+h`.
Since `l_2<…<l_w` are `w−1` distinct integers,
`l_w≥l_2+w−2`, so the right side is at least
`l_2−1+σ_G+T_g−2g−2j−q+h=γ−+σ_G+T_g−2g−2j`.
With `σ_G≥T_g`, `ν≥γ−+2T_g−2g−2j=γ−+g(g−1)−2j`. ∎

**Corollary `ν≥0` in all `w≥2` cases.**

*Proof.* If `j=0`, (ν) gives `ν≥γ−+g(g−1)≥0`. Assume `j>0`.
Then `l_2≥2q−3h` (above), so
`γ−≥q−2h−1=(h−e)/2−1≥2e`, the last step since
`(h−e)/2−1−2e=(h−5e−2)/2=D−1≥0`.
Jump entries satisfy `x≥h−e`: indeed `l_2+x≥3h−e` and `l_2≤2h`.
(Note: the packaged text and Agent 17 §3.2 state `x≥h−e+1` and,
for `e∈{1,2}`, `j≤e`. That is **not** justified at the edge
`l_2=2h`, `x=h−e`, where `l_2+x=3h−e` is allowed by (1); e.g.
`e=1` allows jump entries `h−1,h` pairwise. The argument below
repairs this with no constant change.) Since jump entries are
distinct in `[h−e,h]`, `j≤e+1`. If `j≥3`, the three smallest jump
entries sum to more than `2h` (each `≥h−e`, and `3(h−e)>2h`
since `e<h/5`) and at most `3h<2q`, so by (1) their sum is
`≥3h−e`; their deficits `h−x` are distinct nonnegative integers
summing to `≤e`, while the three largest deficits among `j`
distinct nonnegative integers sum to at least
`(j−1)+(j−2)+(j−3)=3j−6`. Hence `3j−6≤e` when `j≥3`.

- `e≥3`: if `j≤2`, `ν≥2e−2j≥2e−4≥2`; if `j≥3`,
  `2j≤2(e+6)/3` and `ν≥2e−2(e+6)/3=(4e−12)/3≥0`.
- `e=1`: `h≥11` (§1), so `γ−≥(h−1)/2−1≥4`, and `j≤2`; hence
  `ν≥γ−+g(g−1)−2j≥4−4=0`.
- `e=2`: `5h=2q+2≥48` and `h` even give `h≥10`; `D>0` gives
  `h>5e=10`, so `h≥12`. Thus `γ−≥(h−2)/2−1≥4`. Also `j≤2`,
  since `j≥3` would force `3=3j−6≤e=2`. Hence `ν≥4−4=0`. ∎

So **`ν≥0`, i.e. `N_0≥q−h−4`, in all `w≥2` cases. PROVEN.**
(The naive bound `|B_good|≥w+T−1` with `T=p(p+1)/2` is REFUTED
abstractly, Agent 10 §6; only the good entries contribute
untruncated, which is exactly what the `σ_G` lemma captures.)

## 7. Conditional closure given `ν≥0`: slack and residue

Now `B⊆[q−h+1,2h]` nonempty, `Y⊆E`, `Y⊆[2q−2h,4h+2]`, and
`τ≤h` by Lemma T4 once `k≥2` is known. In fact `k` is large:
`|B|≤3h−q` (the interval `[q−h+1,2h]` has `3h−q` integers), so
`ν≥0`, i.e. `2k+|B|−4≥q−h−4`, gives
`2k≥q−h−|B|≥q−h−(3h−q)=2q−4h`, i.e.

```
k ≥ q−2h = (h−e)/2 ≥ 5.                                       (k)
```

(This is the step the packaged text asserted as "`k≥q−2h>2`"
without proof; it does not follow from `ν≥0` alone, but from
`ν≥0` plus `|B|≤3h−q`, Agent 10 §4. In particular `k≥3`, as Lev
requires in §8, and no separate `k=2` case arises.)
Write `U=2∧Y`, `S=U+B`, `b=|B|`, `extra=|S|−N_0≥0` (since
`|S|≥|U|+b−1≥2k+b−4=N_0`), `ν=N_0−(q−h−4)≥0`, and slacks
(Agent 10 §4)

```
δ−=(y_1+y_2)−2(2q−2h)≥1,   δ+=(8h+3)−(y_k+y_{k−1})≥0,
γ−=min B−(q−h+1)≥0,        γ+=2h−max B≥0,
slack=δ−+δ++γ−+γ+≥1,
```

where `y_1<…<y_k` are the elements of `Y`; `δ−≥1` since
`y_1≥2q−2h`, `y_2≥y_1+1`; `δ+≥0` since `y_k≤4h+2`,
`y_{k−1}≤4h+1`; and `min B=l_2`, so this `γ−` agrees with §6.
Exact range caps: `min S=(y_1+y_2)+min B
=2(2q−2h)+δ−+q−h+1+γ−=5q−5h+1+δ−+γ−`, so
`m−min S=e−r−1−δ−−γ−`; `max S=(y_k+y_{k−1})+max B
=10h+3−δ+−γ+`, so `max S−(m+q)=2e+3+r−δ+−γ+`. Hence with
`c−=max(0,e−r−1−δ−−γ−)`, `c+=max(0,2e+3+r−δ+−γ+)`,
`Λ=c−+c+`, Lemma T4 gives `τ≥N_0+extra−Λ`, and

```
Λ ≤ 3e+2+r−min(slack,e−1).                                    (Λ)
```

*Proof of (Λ).* If `slack≥e−1`, we show `Λ≤2e+3+r`. If `c−=0`,
`Λ=c+≤2e+3+r`. If `c−>0` and `2e+3+r−δ+−γ+≤0`, then
`Λ=c−=e−r−1−δ−−γ−<e≤2e+3+r`. Else
`Λ=(e−r−1−δ−−γ−)+(2e+3+r−δ+−γ+)=3e+2+r−slack≤2e+3+r`.
If `slack≤e−2`, we show `Λ≤3e+2+r−slack`. Here
`δ++γ+≤slack≤e−2<2e+3+r`, so `c+=2e+3+r−δ+−γ+` exactly. If
`c−>0`, `Λ=3e+2+r−slack`. If `c−=0`,
`Λ=2e+3+r−δ+−γ+=(3e+2+r−slack)−(e−1−δ−−γ−)`, and
`δ−+γ−≤slack≤e−2<e−1`, so `Λ<3e+2+r−slack`. ∎

**Case 1: `slack≥e−1`.** Then `Λ≤2e+3+r≤2e+5` and
`h≥τ≥N_0+extra−Λ≥q−h−4−(2e+5)=5q−11h−9`
(using `ν,extra≥0` and `q−2e=5q−10h`), i.e. **`12h≥5q−9`**.
**This slack case is where the constant `−9` comes from.** ∎

Henceforth `slack≤e−2` (so `e≥3`, since `slack≥1`); then
`Λ≤3e+2+r−slack≤3e+3`. Let `d=gcd{y−y_1:y∈Y}≥1` (`k≥5`, so
differences exist and not all are `0`); `Y`, hence `U`, lies in
one residue class mod `d`. Let `R` be the number of residue
classes mod `d` occupied by `B`.

**Case 2: `R≥2`** (forces `d≥2`). Split `B` into its nonempty
class pieces `B_1,…,B_R`; the sets `U+B_i` are pairwise disjoint
(distinct classes mod `d`), each of size
`≥|U|+|B_i|−1≥2k+|B_i|−4`. Summing,
`|S|≥R(2k−4)+b=N_0+(R−1)(2k−4)`, so
`extra≥(R−1)(2k−4)≥2k−4≥2q−4h−4` by `(k)`. Then
`h≥τ≥q−h−4+(2q−4h−4)−(3e+3)=9q−20h−11`
(using `3e=15h−6q`), i.e. `21h≥9q−11`, which implies
`12h≥5q−9` since `(9q−11)/21−(5q−9)/12=(3q+57)/252>0`. ∎

**Case 3: `d≥2`, `R=1`.** Then `S` lies in one residue class
mod `d`. The actual below-window loss is the number of elements
of `S` in `[min S,m−1]`, an interval of `c−` integers (if
`c−>0`), at most `ceil(c−/d)` of which lie in one class;
similarly above-window loss `≤ceil(c+/d)`. Total loss
`≤ceil(c−/d)+ceil(c+/d)≤(c−+c+)/d+2≤(3e+3)/2+2`. Hence
`h≥τ≥q−h−4−(3e+3)/2−2`, i.e. `19h≥8q−15`
(multiplying by `2` and using `3e=15h−6q`), which implies
`12h≥5q−9` since `(8q−15)/19−(5q−9)/12=(q−9)/228>0` for
`q≥23`. (Agent 17 §3.2 records a sharper `19h≥8q−12`; the
conservative `−15` suffices and is what is proved here.) ∎

It remains **Case 4: `d=1`, `slack≤e−2`** (saturation), §8.

## 8. Saturation via Lev / Freiman–Low–Pitman

Primary cross-check: [original Freiman–Low–Pitman, Theorem 1, p. 165](https://numdam.org/item/AST_1999__258__163_0.pdf#page=4). If the restricted sumset had size below `5k/2−5`, its integer excess above `2k−3` would be at most `(k−5)/2`. The theorem would put the normalized set in a progression of length at most `2k−3`; the gcd-one hypothesis forces step one, contradicting diameter at least `2k−2`.

In Case 4, `Λ≤3e+2+r−slack`, so
`h≥τ≥q−h−4+ν+extra−(3e+2+r−slack)`. A short rearrangement
(using `e=5h−2q`) shows `12h≥5q−9` follows from the criterion

```
ν + extra ≥ e−3+r−slack.                                       (C)
```

(Indeed the displayed bound gives
`17h≥7q−6+ν+extra−r+slack`; inserting (C) gives
`17h≥7q−9+e=5q+5h−9`.) Now
`extra≥extra_U:=|2∧Y|−(2k−3)`, since
`|S|≥|U|+b−1` gives `extra=|S|−(2k+b−4)≥|U|−2k+3`.
Normalize `Y'=Y−y_1`, diameter `ℓ=y_k−y_1`, so `0,ℓ∈Y'`,
`gcd(Y')=d=1`, `k≥5≥3` by `(k)`, and `|2∧Y|=|2∧Y'|`.
Pair diameter `P=(y_k+y_{k−1})−(y_1+y_2)
=(8h+3−δ+)−(4q−4h+δ−)=2h+2e+3−(δ−+δ+)`
(since `12h−4q=2h+2e`); with `slack≤e−2`,
`δ−+δ+≤e−2−γ−−γ+`, so

```
P ≥ 2h+e+5+γ−+γ+.                                             (P)
```

Classical theorems (Lev, *Restricted set addition in groups, I.
The classical setting*, J. London Math. Soc. 62 (2000), 27–40;
author's PDF https://math.haifa.ac.il/seva/Papers/rsa1.pdf,
Theorem 1 (Lev) and Theorem A (Lev's statement of
Freiman–Low–Pitman, cross-checked against the FLP original Theorem 1
linked above); Lev's statements primary-source checked; FLP original:
G. A. Freiman, L. Low, J. Pitman, *Sumsets with distinct summands
and the Erdős-Heilbronn conjecture on sums of residues*,
Astérisque 258 (1999), 163–172).
For `A⊆[0,ℓ]`, `0,ℓ∈A`, `gcd(A)=1`, `n=|A|`:

- **Freiman–Low–Pitman** (`n≥3` as used here — a restriction of
  Lev Theorem A's `n≥2` statement, safe since the application has
  `n=k≥5`): if `ℓ≥2n−2` then
  `|2∧A|≥5n/2−5`; (full form: `|2∧A|≥(ℓ+n)/2+n−7/2` if
  `ℓ≤2n−3`).
- **Lev** (`n≥3`): if `ℓ≤2n−5` then `|2∧A|≥ℓ+n−2`; if
  `ℓ≥2n−4` then `|2∧A|≥(θ+1)n−6`, `θ=(1+√5)/2`.

The Freiman–Lev bound `|2∧A|≥3n−7` (Lev's Conjecture 1, for
`n>7`) is **not** used. A claimed
proof now exists (Wang–Tang, arXiv:2608.04760v2, Aug 2026); it is
neither used nor audited here, and nothing below depends on it. Apply with `A=Y'`, `n=k`. Every `ℓ` is covered:
`ℓ≤2k−5` (Lev low), `ℓ∈{2k−4,2k−3}` (Lev golden),
`ℓ≥2k−2` (Freiman–Low–Pitman). We show (C) in each branch,
using `ν≥0`, `r≤2`, `slack≥1`, `k≥q−2h`.

- **`ℓ≥2k−2` (FLP):** `extra_U≥5k/2−5−(2k−3)=k/2−2`. It
  suffices that `k/2−2≥e−3+r−slack`, i.e.
  `k≥2e−2+2r−2slack`. But `k≥q−2h` and
  `(q−2h)−(2e−2+2r−2slack)=D+2−2r+2slack≥1+2−4+2=1>0`,
  using `q−2h−2e=D`. Margin at least `1/2` in `extra_U`. ∎
- **`ℓ∈{2k−4,2k−3}` (Lev golden):**
  `extra_U≥(θ+1)k−6−(2k−3)=(θ−1)k−3`. Then, with `k≥q−2h`,
  `extra_U−(e−3+r−slack)≥(θ−1)(q−2h)−e−r+slack`
  `=(θ+1)q−(2θ+3)h−r+slack` (substituting `e=5h−2q`).
  Since `D≥1`, `12h≤5q−1`, so this is at least
  `(θ+1)q−(2θ+3)(5q−1)/12−r+slack`
  `=q(2θ−3)/12+(2θ+3)/12−r+slack`
  `≥q(2θ−3)/12+(2θ−9)/12` (as `r≤2`, `slack≥1`).
  In this regime `q≥25` (§1) and `2θ−3>0`, so it is at least
  `[25(2θ−3)+(2θ−9)]/12=(52θ−84)/12>0`, since
  `θ=(1+√5)/2>21/13` (equivalently `√5>29/13`, as
  `5>841/169=4.976…`). Hence (C) holds with positive margin,
  by this analytic bound alone; no finite check is used. ∎
- **`ℓ≤2k−5` (Lev low):** `extra_U≥ℓ+k−2−(2k−3)=ℓ−k+1`.
  Keep `ν=2k+b−q+h` (from `ν=N_0−(q−h−4)`), so
  `ν+extra_U≥k+b−q+h+ℓ+1`. Here `b≥2`: indeed
  `diam B=(2h−γ+)−(q−h+1+γ−)=3h−q−1−γ−−γ+`, and
  `γ−+γ+≤slack−δ−≤e−3`, so
  `diam B≥3h−q−e+2=q−2h+2≥7>0`.
  Also `P≤2ℓ−2`: `P=(y_k−y_1)+(y_{k−1}−y_2)≤ℓ+(ℓ−2)`, since
  `y_2≥y_1+1` and `y_{k−1}≤y_k−1` (valid for `k≥3`).
  With (P), `ℓ≥h+e/2+7/2+(γ−+γ+)/2`. And `ℓ≤2k−5` gives
  `k≥(ℓ+5)/2`. Hence
  `ν+extra_U≥(ℓ+5)/2+2−q+h+ℓ+1=3ℓ/2−q+h+11/2`
  `≥5h/2−q+3e/4+43/4+3(γ−+γ+)/4`.
  The excess over `e−3+r−slack` is
  `e/4+55/4+3(γ−+γ+)/4−r+slack` (using `5h/2−q=e/2`),
  which is `>0` since `r≤2`, `slack≥1`. Hence (C) holds with
  large margin. ∎

Thus (C) holds in Case 4, giving `12h≥5q−9`. Combined with
Cases 1–3, **`w≥2, e>0 ⇒ 12h≥5q−9`, PROVEN modulo the cited
Lev / Freiman–Low–Pitman theorems.** ∎

## 9. Assembly, constants, and what is not claimed

Assume `q≥23`, `e>0`. If `D≤0`, `12h≥5q`. Else §§5–8 give
`D≤27` (`w≤1`) or `D≤9` (`w≥2`). Hence

**Claim B: `q≥23, e>0 ⇒ 12h≥5q−27`, with `12h≥5q−9` if `w≥2`.
PROVEN modulo Lev / Freiman–Low–Pitman (§8 only; the `w≤1`
branch uses no restricted-sum citation).**

Constants: `−27` comes solely from `w=1,p≥4,σ≤2h` AM–GM
(`4D<30√h+35−3h≤110`); `w=0` gives `−22`, `w=1,p≤3` gives
`D<13`. `−9` comes solely from the slack case
(`Λ≤2e+5`, `h≥5q−11h−9`); residue cases give the stronger
`21h≥9q−11` / `19h≥8q−15`, saturation holds with margin.
No sharpness claim for `−27` or `−9` is made or implied
(**UNRESOLVED**).

Not claimed here: the unconditional-in-`e` bound and its sharpening
`12h≥5q−12` (see [`claim-c-direct.md`](claim-c-direct.md),
[`sharper-finite-bound.md`](sharper-finite-bound.md); both still
conditional on safe `A`, `|A|≥q+2`), full boundary exclusion
(see [`boundary-exclusion.md`](boundary-exclusion.md)), Lean
formalization of Claims B/C or the sharper bound, `4/9`, sharpness,
originality (UNRESOLVED). Safe wording: "Claim B dichotomy branch
`e>0 ⇒ 12h≥5q−27` (`w≥2 ⇒ 12h≥5q−9`) for safe `A`, `|A|≥q+2`,
`q≥23`: PROVEN modulo the cited classical
theorems of Lev and Freiman–Low–Pitman; not Lean-formalized;
originality UNRESOLVED." Not safe: "Lean-verified 5/12", unqualified
"analytic 5/12" for the unconditional-in-`e` statement, "first/new/
strongest known".
