# Claim C, direct route — unconditional `12h ≥ 5q−27` without finite checks

Labels (only): PROVEN, FORMALLY VERIFIED, COMPUTATIONALLY VERIFIED,
CONJECTURED, UNRESOLVED, REFUTED. Nothing here is peer-reviewed.
No novelty, priority, first, or strongest-known claim is made;
originality is **UNRESOLVED** (see [`../prior-art.md`](../prior-art.md)).

Attribution: respectful continuation of existing Erdős #361 research,
not competing with, correcting, or surpassing it; no collaboration or
endorsement implied. Cinna Davis's eventual exact formula (unreviewed,
no effective threshold; stronger eventually/asymptotically if correct)
and restricted-sum work including Section 4 are credited prominently,
generally (see [`../ACKNOWLEDGMENTS.md`](../ACKNOWLEDGMENTS.md)).
Davis §4 is **not** cited for the saturation step, equation (4),
Lemma T4, the jump window, `ν≥0`, or anything in the boundary step
below. Zhuang–Li–Cai–Yang §15 Question 3 p. 56 (arXiv:2612.28414),
Alon (1987), Matijasevick (arXiv:2611.17205), Lev, and
Freiman–Low–Pitman are credited. AI systems assisted with auditing,
computation, formalization, and drafting.

## Theorem (Claim C) and exact label

Notation: `q=ceil(m/3)≥23`, `m=3q−r`, `r∈{0,1,2}`, `c=2q−r`,
`H=[c,m]`, `|H|=q+1`, `A⊆{1,…,m}` safe (no subset sums to `2m`),
`|A|≥q+2`, `h=|H∖A|`, `e=5h−2q`, `X=A∩[1,q]`, `a=|X|`,
`w` = number of entries of `X` exceeding `h`, `E=A∩[1,c−1]`,
`D=5q−12h` (Claim C is `D≤27`). Then

```
12h ≥ 5q − 27,   hence   liminf h/|H| ≥ 5/12
```

along hypothetical examples. Classification: **PROVEN modulo
Claim B and its cited classical restricted-sum theorems
(Lev / Freiman–Low–Pitman), together with Claim A**; the boundary
step below is analytic and needs **no finite boundary checks and no
computer assistance**. It is **not** FORMALLY VERIFIED: Lean covers
Claim A (`5h>2q−3`) only; Claims B and C are not Lean-formalised
(see [`../lean/README.md`](../lean/README.md)). "Analytic" is
justified only with the modulo-Claim-B qualifier; unqualified
"analytic 5/12" is not used. The strictly stronger full boundary
exclusion (`e∈{−2,−1,0}` impossible for all `q≥23`) is a separate
statement, **COMPUTATIONALLY VERIFIED** in
[`boundary-exclusion.md`](boundary-exclusion.md); it is **not**
needed for Claim C, and a purely analytic proof of it is
**UNRESOLVED**. `4/9`, sharpness, and the full conjecture are
**UNRESOLVED**.

Inputs, stated exactly:

- **Claim A** ([`corrected-proof.md`](corrected-proof.md), also
  FORMALLY VERIFIED in Lean): `5h>2q−3`, i.e. `e≥−2` since `e` is an
  integer. From the same file this proof uses only Lemma 1 (central
  interval: a safe set has `≤u+1` members in `[c−u+1,c+u]`, `u≥1`)
  and Lemma 2 / equation (1) (a subset sum `z∈[0,2q]` of `E`
  satisfies `z≤2h` or `z≥2q−2h`), both `e`-independent, plus the
  standard facts `|ΣG|≥T_g+1` (`T_g=g(g+1)/2`) for `g` distinct
  positive integers, `|U+V|≥|U|+|V|−1`, `|2∧Y|≥2k−3`, and the
  subset-sum gap lemma of corrected proof §7 (covering proof
  restated in [`claim-b-supplement.md`](claim-b-supplement.md) §5,
  "Gap bound"; §6 below cites it and derives the entry-cap bound
  `G≤h−p*+1` from it).
- **Claim B** ([`claim-b-supplement.md`](claim-b-supplement.md);
  summary in [`dichotomy-5-12.md`](dichotomy-5-12.md)):
  `e>0 ⇒ 12h≥5q−27` (and `≥5q−9` if `w≥2`), PROVEN modulo
  Lev/Freiman–Low–Pitman. The boundary argument below is independent
  of Claim B's saturation step; Claim C inherits exactly Claim B's
  dependence, no more and no less.

So by Claims A and B only the boundary `e∈{−2,−1,0}` is open, and
the task is to show no boundary parameters violate Claim C.

## 1. Violating boundary parameters are large

At `e∈{−2,−1,0}`, `2q=5h−e`, so `h≡e (mod 2)` and
`2D=10q−24h=h−5e`. Hence `D>27` forces `h>54+5e`, i.e. with parity

- `e=−2`: `h≥46`, `q≥116`;
- `e=−1`: `h≥51`, `q≥128`;
- `e=0`: `h≥56`, `q≥140`.

All boundary parameters with `h≤44` already satisfy Claim C and need
no exclusion. Sections 4–6 exclude boundary cases with `h≥43` in
every `w` regime — well below the violating thresholds — with no
finite check. (Also `q≥23` with `e∈{−2,−1,0}` forces `h≥9`.)

## 2. Setup and the forbidden interval

`q−2h=(h−e)/2>0`, so `2h<q`; `2q−2h=3h−e`; `q=(5h−e)/2`;
`4h−q=(3h+e)/2`; `q−h=(3h−e)/2`. `X⊆E` since `q≤2q−r−1`. Large
entries `l_i∈(h,q]` satisfy `l_i≤2h` by (1): the alternative
`l_i≥3h−e` is impossible since `3h−e−q=(h−e)/2>0`.

**(F)** `ΣX∩(2h,3h−e)=∅`: any `z` in the interval is `<3h−e≤2q`,
so (1) applies to the `E`-subset sum `z`. In particular
`ΣX∩(2h,3h)=∅`. The greatest element `s` of `ΣX` with `s≤q` exists
(`0∈ΣX`) and `s≤2h`: `s≤q=(5h−e)/2<3h` and `s∉(2h,3h)` by (F).

## 3. Equations (2′), (G2′), (4′) at the boundary

Assume `h−e≥4` (true: `h≥9`, `e≤0`). These re-derive the corrected
proof's (2)/(4) for `e∈{−2,−1,0}`, where the attached versions
assume `e≤−3`.

**(2′)** For `z∈ΣX`, `z≤2h`, `Y(z)=A∩[q+1,q−r+z+1]`:
`ceil(z/2)+1−a ≤ |Y(z)| ≤ max(0,z−h+e+3)`.

- Lower: `t` = #holes in `[0,z]` satisfies `t≥ceil(z/2)` (Lemma 2
  pairs, `z≤2h<q`). Lemma 1 with `u=q−z−1≥1` (since
  `q−z≥q−2h=(h−e)/2≥2`): the interval `[q−r+z+2,m−z−1]` contains
  `≤q−z` chosen points, above it exactly `z+1−t` chosen points
  `m−d`, `d≤z`; since `|A|≥q+2`, at least `t+1` chosen points are
  `≤q−r+z+1`. If that endpoint exceeds `q` they split into `X`
  (`≤a`) and `Y(z)`; if not, `Y(z)=∅` and `t+1≤a`. Either way
  `|Y(z)|≥ceil(z/2)+1−a`. This split closes the endpoint edge for
  every `(r,z)`.
- Upper: each `y∈Y(z)` lies in `E` (`y≤q−r+z+1≤2q−r−1` ⇔ `z+2≤q`,
  from `z≤2h` and `h−e≥4`) and `y>q>2h`; also
  `y≤q−r+z+1≤q+2h+1≤2q` since `q−2h=(h−e)/2≥5`
  (`h≥9`, `e≤0`), so (1) applies to the
  singleton sum `y`, giving `y≥2q−2h=3h−e`. Distinct-index pairs in
  `[z+1,q]` summing to `y` number `max(0,ceil((y−2z−2)/2))`
  (smaller index in `[z+1,floor((y−1)/2)]`; larger index `≤q−r≤q`
  since `y≤q−r+z+1`); the pairs are disjoint, each needs a hole in
  `[z+1,q]` (Lemma 2 argument with `E`-subset `{y}`, disjoint from
  `H`), and only `h−t` holes lie there. Hence
  `y≤2z+2+2(h−t)≤z+2h+2` (also valid when the pair count is `0`,
  since then `y≤2z+2`). So `Y(z)⊆[3h−e,z+2h+2]`, an interval of
  `z−h+e+3` integers. ∎ Note no vanishing at `z≤h` is claimed or
  needed (the upper bound there is `≤e+3∈{1,2,3}`).

**(G2′)** `z∈ΣX`, `z≤2h`, `z>2a−2` ⇒ `z≥2h−2e−4−2a`. Indeed
`ceil(z/2)+1−a≥1`, so the upper bound in (2′) is not the `max` with
`0`, and `z−h+e+3≥z/2+1−a` rearranges to the claim. ∎

**(4′)** With `Y=Y(s)`, `k=|Y|≥2`, and nonempty
`B⊆ΣX∩[4h−q,2h]`: `h≥2k+|B|−4−L`, where `L=max(0,3+2e+r)≤5`.

- `Y⊆[3h−e,s+2h+2]⊆[3h−e,4h+2]`, and `Y⊆E` by the (2′) upper
  argument at `z=s`. Each element of `S=(2∧Y)+B` is an `E`-subset
  sum: the `X`-subset representing the `B`-summand is disjoint from
  the two `Y`-elements since `X≤q<Y`. `|S|≥(2k−3)+|B|−1`.
- Range: `min S≥2(3h−e)+(4h−q)=(15h−3e)/2=3q≥m`;
  `max S≤(4h+2)+(4h+1)+2h=10h+3` (two *distinct* `Y`-elements);
  `m+q=4q−r=10h−2e−r`. So `S` exceeds `m+q` only inside
  `(m+q,10h+3]`, exactly `L` integers; nothing lies below `m`.
  Hence `≥|S|−L` elements of `S` lie in `[m,m+q]`; their
  complements to `2m` are distinct elements of `[m−q,m]=H` omitted
  from `A` (else, with the disjoint `E`-subset, they would sum to
  `2m`). So `h≥|S|−L≥2k+|B|−4−L`. ∎ The loss is exactly the
  top-end overflow `L≤5`.

## 4. Case `w≥2`: boundary forces `h≤22`

Two large entries sum to `>2h` and `≤4h≤2q`, so by (F) their sum is
`≥3h−e`; `3h−e` is even, so `l_i≥q−h+1=(3h−e)/2+1` for `i≥2`.
Write `β=2h−l_2∈[0,h)`, `G` = {small entries `≤β`}, `J` = remaining
small entries, `g=|G|`, `j=|J|`.

- `j≤1`, and then only if `e=0`, `β=0`, entry `h`: `y∈J` gives
  `l_2+y∈(2h,3h]`, a `ΣX` element `≤3h≤2q`; (F) excludes it for
  `e<0` (since `3h<3h−e`) and forces `l_2+y=3h`, i.e. `y=h+β≤h`,
  for `e=0`. (This exceptional subcase is tolerated here; it is
  excluded outright in the full-exclusion proof, but Claim C does
  not need that.)
- `σ_G=sum(G)≤2h−l_w`: otherwise the first prefix of `G` exceeding
  `2h−l_w` (previous prefix `≤2h−l_w`, step `≤β<h`) gives
  `l_w+prefix∈(2h,2h+β]⊂(2h,3h)`, against (F). Empty `G` is
  trivial.
- `B={l_i+t : i≥2, t∈ΣG}⊆[l_2,2h]⊆[4h−q,2h]`
  (`l_2−(4h−q)≥1−e≥1`), nonempty, `|B|≥(w−1)+(T_g+1)−1=w+T_g−1`.
- `s≥max B≥l_2+w+T_g−2≥q−h+w+T_g−1`; with `s≤2h`,
  `w+T_g≤(h+e)/2+1≤h/2+1` and `a=w+g+j≤w+T_g+1≤h/2+2`
  (`g≤T_g`, `j≤1`).
- `k≥ceil(s/2)+1−a≥h/4−1/2` (using `s≥q−h+1≥3h/2+1`), so `k≥2`
  already for `h≥9` by integrality. (4′) then gives
  `h≥s+2−2a+w+T_g−1−4−L≥q−h+2T_g−2g−2j−4−L≥3h/2−11`
  (`q−h≥3h/2`, `2T_g−2g=g(g−1)≥0`, `j≤1`, `L≤5`), i.e. `h≤22`. ∎

## 5. Case `w=1`: `h≥36` impossible

Let `x` be the large entry, `β=2h−x`, `G,J,g,j` as in §4.
Identically `j≤1` and `σ_G≤β` (first prefix exceeding `β` gives
`x+prefix∈(2h,2h+β]⊂(2h,3h)`). Assume `h≥36`.

- `T_g≤σ_G≤β<h`, `a≤g+2`, and `x>2a−2`: since `x>h` it suffices
  that `h≥2a−2`; otherwise `h≤2g+2` with `T_g<h`, forcing `g≤3`,
  `h≤8`, contradiction.
- (G2′) at `z=x` (`x≤2h`, `x>2a−2`): `x≥2h−2e−4−2a`, so
  `β≤2e+4+2a≤4+2a`, hence `T_g≤2g+8`, `g≤5`, `a≤7`, and
  `x≥2h−18≥4h−q` (last step holds for `h≥36`, since
  `4h−q≤3h/2`; it is not an equivalence for `e<0`).
- `B={x+t : t∈ΣG}⊆[x,2h]⊆[4h−q,2h]`, `|B|≥T_g+1`;
  `s≥x+σ_G≥x+T_g`; `k≥h−15≥2`. (4′):
  `h≥x+2T_g−2a−1−L≥2h−2e−5−L+2T_g−4a≥2h−20`, using
  `2T_g−4a≥−10` for `g≤5` (values `−8,−10,−10,−8,−4,2` at
  `g=0,…,5`, worst case `a=g+2`) and `−2e−5−L≥−10` (worst
  `e=0,L=5`). Hence `h≤20<36`, contradiction. ∎

## 6. Case `w=0`: `h≥43` impossible

All entries are `≤h`; `a=p`. Gap lemma: consecutive subset sums of
`x_1<…<x_{p*}` differ by `≤G=max_i(x_i−S_{i−1})` (covering proof:
corrected proof §7, restated in claim-b-supplement §5); the entry cap `x_i≤h−p*+i` and
`S_{i−1}≥i(i−1)/2` give `G≤h−p*+1`.

- Subcase `σ=sum(X)≤2h`: `p=0` is impossible by (2′) at `z=0`
  (`1≤|Y(0)|≤max(0,−h+e+3)=0`). For `p≥1`,
  `σ≥T_p≥2p−1>2p−2`. By (G2′) no subset sum lies in
  `(2p−2,2h−2e−4−2p)` (elements of this interval are
  `<2h−2e−4−2p≤2h`, since `−2e−4−2p≤−2p<0` for `p≥1`, so (G2′)
  applies), and `σ` itself is `≥2h−2e−4−2p`. If `3p<h−2e−3` then
  the interval is nonempty (gap bound `2h−2e−2−4p>2p+2e+4>0` in
  this branch). Explicitly: let `u` be the greatest subset sum
  `≤2p−2` (exists: `0`) and `v` the smallest subset sum `>2p−2`
  (exists: `σ`); `u,v` are consecutive subset sums and
  `v≥2h−2e−4−2p`, so they differ by
  `≥2h−2e−2−4p>h−p+1≥G`, contradiction. Else `h≤3p+3` and
  `T_p≤2h≤6p+6` give `p≤12`, `h≤39`. So `h≥40` is impossible
  here. ∎
- Subcase `σ>2h`: the first prefix exceeding `2h` is `≤3h` (steps
  `≤h`) and `∉(2h,3h−e)` by (F). For `e<0` it lies in
  `(2h,3h]⊂(2h,3h−e)`: impossible, so `σ≤2h` always. For `e=0` it
  equals `3h` with previous prefix `2h` and step `h` (a previous
  prefix exists since a single entry is `≤h<2h`), so `h∈X` and a
  subset of `X'=X∖{h}` sums to `2h`. Moreover `sum(X')=2h`: if
  `sum(X')≥3h`, prefixes of `X'` (steps `≤h−1`) first reaching
  `≥3h` come from a prefix `≤2h` (previous prefix `∉(2h,3h)` by
  (F), and a previous prefix exists, possibly `0`) by a step
  `≤h−1`, landing in `(2h,3h−1]` — but `≥3h` by choice of the
  prefix — contradiction; so `sum(X')≤2h`, and the
  sub-subset summing to `2h` gives equality.
  Gap argument on `X'` (`p*=p−1≥1` since `sum(X')=2h>0`; entries
  `≤h−1`, so its gap bound is `G'≤h−p*`): no subset sum of `X`
  (hence none of `X'`) lies in `(2p−2,2h−4−2p)`, by (G2′) with
  `a=p`, `e=0`. The greatest subset sum of `X'` that is `≤2p−2`
  (exists: `0`) and the smallest that is `>2p−2` (exists: `2h`)
  are consecutive subset sums of `X'` differing by `≥2h−6−4p*`;
  if `3p*<h−6` this exceeds `G'≤h−p*`, contradiction. Else `h≤3p*+6` and
  `T_{p*}≤2h≤6p*+12` give `p*≤12` (at `p*=13`, `T=91>90`) and
  `h≤42`. So `h≥43` is impossible. ∎

## 7. Assembly

`e>0`: Claim B gives `12h≥5q−27`. `e≤0`: Claim A gives
`e∈{−2,−1,0}`; violating Claim C needs `h≥46/51/56` (§1), excluded
by §§4–6 (`w≥2⇒h≤22`; `w=1`, `h≥36` impossible; `w=0`, `h≥43`
impossible). Hence `12h≥5q−27` for `q≥23`, and
`h/|H|≥(5q−27)/(12(q+1))`, so `liminf h/|H|≥5/12`. Margins are
wide (tightest: `w=0` exclusion from `h≥43` against violation from
`h≥46`). No finite check, search, or computer assistance is used in
§§1–6; the arithmetic above is hand-checkable. The finite boundary
checks in [`boundary-exclusion.md`](boundary-exclusion.md) settle
only the strictly stronger full-exclusion statement and are **not**
load-bearing for Claim C.

Safe wording: "Explicit `12h≥5q−27` for `q≥23`, hence
`liminf h/|H|≥5/12`, proven modulo Claim B and its cited classical
restricted-sum theorems (Lev/Freiman–Low–Pitman) together with
Claim A; the boundary step is analytic and needs no finite check;
full boundary exclusion is computer-assisted (COMPUTATIONALLY
VERIFIED); not Lean-formalised; originality UNRESOLVED; not
peer-reviewed." Not justified: "analytic 5/12" without the
modulo-Claim-B qualifier; "Lean-verified 5/12"; "boundary excluded
analytically"; "first / new / strongest known"; any claim that the
finite checks were unnecessary for full exclusion (they were
unnecessary only for Claim C).
