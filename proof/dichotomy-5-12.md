# A 2/5–5/12 dichotomy for the half-cutoff omission bound

Status: summary. The proof is
[`claim-b-supplement.md`](claim-b-supplement.md), which is
self-contained; this file alone is a compressed sketch and does not
by itself justify the label. Together: **PROVEN** for `q ≥ 23`
modulo the cited classical theorems of Lev and Freiman–Low–Pitman
(§5; supplement §8). Not peer-reviewed. No novelty, priority,
first, or strongest-known claim is made; originality is **UNRESOLVED**
(see [`../prior-art.md`](../prior-art.md)). AI systems assisted with proof search, auditing,
and drafting.

Attribution: this is a respectful continuation of existing Erdős #361
research. Cinna Davis's eventual exact formula (unreviewed, no effective
threshold; stronger eventually/asymptotically if correct) and
restricted-sum work are credited prominently; Zhuang–Li–Cai–Yang §15
Question 3 p. 56, Alon (1987), and Matijasevick are credited for the
asymptotic/exact-formula context. The restricted-sumset theorems in §5
are Lev / Freiman–Low–Pitman, not Davis §4 (different statement; see
[`../verification/README.md`](../verification/README.md) and
[`../ACKNOWLEDGMENTS.md`](../ACKNOWLEDGMENTS.md)). Cinna Davis's
eventual exact formula and restricted-sum work, including Section 4,
are credited prominently and generally; step-level correspondence is
UNRESOLVED and Davis §4 is not cited for the saturation step, equation
(4)/Lemma T4, the jump window, `ν≥0`, or the boundary step. Lev and
Freiman–Low–Pitman are credited for the restricted-sumset theorems.
No collaboration or endorsement is implied.

## Theorem (dichotomy)

Let `q = ceil(m/3) ≥ 23`, `H = [floor(2m/3), m] ∩ Z`, `|H| = q+1`.
Let `A ⊆ {1,…,m}` have no subset summing to `2m`, `|A| ≥ q+2`, and
`h = |H ∖ A|`. Write `e = 5h − 2q`. Then either

- `e ≤ 0` (with `5h > 2q−3` from the corrected proof, so
  `e ∈ {−2,−1,0}`), or
- `12h ≥ 5q − 27`.

In particular no `h` lies strictly between the `2/5` boundary regime
and `5q/12 − 27/12` for large `q`. This file alone does not prove an
unconditional-in-`e` constant above `2/5`: the boundary cases
`e ∈ {−2,−1,0}` are handled in
[`claim-c-direct.md`](claim-c-direct.md), which shows, by an analytic
boundary step, that no boundary parameters violate `12h ≥ 5q−27`
(finite boundary checks are unnecessary for that conclusion), giving
unconditional-in-`e` `12h ≥ 5q−27` **PROVEN** modulo Lev/FLP (via
Claim B) and Claim A, still conditional on safe `A`, `|A|≥q+2`,
`q≥23` (`A=H` is safe with `h=0`).
The strictly stronger full exclusion of `e ∈ {−2,−1,0}` is
**COMPUTATIONALLY VERIFIED** in
[`boundary-exclusion.md`](boundary-exclusion.md) and is not needed
for the unconditional-in-`e` bound. The full all-even conjecture remains
**UNRESOLVED**.

Refinements proved below: `w ≥ 2, e > 0 ⇒ 12h ≥ 5q−9`;
`w ≤ 1, e > 0 ⇒ 12h ≥ 5q−27`, where `w` is the number of entries of
`X = A ∩ [1,q]` exceeding `h`.

## 1. Setup and inputs

Write `m = 3q−r`, `r ∈ {0,1,2}`, `H = [2q−r, m]`, `D = 5q−12h`
(`2D = h−5e`). Assume `e > 0` and `D > 0` (else `12h ≥ 5q`). Then
`2h < q`, `e < h/5`, `h ≥ 11`, `q−2h = (h−e)/2 > 4`. Split `X` into
`p` small entries (`≤ h`) and `w` large entries `l_1 < … < l_w` in
`(h, q]`; every large entry is `≤ 2h` by (1) below.

Inputs from [`corrected-proof.md`](corrected-proof.md) (same
notation; full derivations in the supplement): equation (1) —
every subset sum `z ∈ [0,2q]` of `E = A ∩ [1,2q−r−1]` satisfies
`z ≤ 2h` or `z ≥ 2q−2h`; equation (2) lower bound
`|Y(z)| ≥ ceil(z/2)+1−a` for `Y(z) = A ∩ [q+1, q−r+z+1]`,
`a = |X|`, including the endpoint edge `(r,z) ∈ {(1,0),(2,0),(2,1)}`;
and truncated equation (4) (Lemma T4): for `Y ⊆ E`, `q < min Y`,
`k = |Y| ≥ 2`, nonempty `B ⊆ ΣX`, with the disjointness hypotheses
there, `τ := |(2∧Y+B) ∩ [m,m+q]| ≤ h`, with exact two-sided range
loss (ideal window `B ⊆ [4h−q,2h]`: loss `≤ 2e+3+r ≤ 2e+5`).

## 2. Case `w ≤ 1`: `12h ≥ 5q−27`

Lemma G2: if `z ∈ ΣX`, `z ≤ q−2`, `z > 2a−2`, then
`z ≥ 2h−2e−4−2a`. (Equation (2) lower bound against
`Y(z) ⊆ [2q−2h, z+2h+2]` by pair-hole counting.)
Small entries `P` have subset-sum gaps `≤ G ≤ h−p+1`
(`x_i ≤ h−p+i`, prefix sums `≥ i(i−1)/2`). Crossing 1: if total
`σ > 2h` then `p ≤ e+1` (gap must jump `(2h, 2q−2h)`).
Crossing 2: if `σ > 2a−2` then `3p+4w ≥ h−2e−3` (gap must jump the
G2 interval). For `w=0`: `σ>2h` gives `D≤3`; `σ≤2h` gives
`p<2√h`, `4D<30√h+15−3h≤90`, `D≤22` (`p=0` gives `D≤5`).
For `w=1, p≥4`: similarly `D≤5` or `4D<30√h+35−3h≤110`, `D≤27`.
For `w=1, p≤3`: the large entry `x` lies in the T4 ideal window
when `D>6+2p`, `k=|Y(s)|≥2`, and T4 gives `D≤16`. ∎

## 3. Case `w ≥ 2`: the joint input `ν ≥ 0`

Let `s` be the greatest subset sum of `X` with `s ≤ q` (so `s ≤ 2h`),
`Y = Y(s)`, `k = |Y|`, `B = B_good = {l_i+t ≤ 2h : i≥2, t∈Σ(small)}`,
`N0 = 2k+|B|−4`, `ν = N0−(q−h−4)`. Split small entries by `l_2`:
good `G = {x ≤ β}`, `β = 2h−l_2`, jump `J`; `g=|G|`, `j=|J|`,
`γ− = l_2−(q−h+1) ≥ 0` (since `l_2 ≥ q−h+1` by (1)).

Lemma: `σ_G := sum(G) ≤ 2h−l_w`. Hence `B ⊇ L'+ΣG`
(`L'={l_2,…,l_w}`), `|B| ≥ w−1+T_g` (`T_g=g(g+1)/2`, using
`|ΣG| ≥ T_g+1`), `s ≥ l_w+σ_G`, and
`ν ≥ γ− + σ_G + T_g − 2g − 2j ≥ γ− + g(g−1) − 2j`.

Proof: prefix sums of `G` increase by `≤ β < h−e` (if `j=0`,
`β ≤ (h+e)/2−1`; if `j>0`, `β ≤ e`). First prefix exceeding
`2h−l_w` would give subset sum `l_w+p ∈ (2h, 2q−2h)`, against (1).
The rest is counting as displayed, with equation (2) at `s`. ∎

If `j=0`, `ν ≥ 0` immediately. If `j>0`, then `l_2 ≥ 2q−3h`, so
`γ− ≥ (h−e)/2−1 ≥ 2e`. Jump entries are distinct in `[h−e, h]`
(not `[h−e+1,h]`: `l_2=2h`, `x=h−e` gives `l_2+x=3h−e`, allowed
by (1)), so `j≤e+1`. If `j≥3`, the three smallest jump entries
sum to `≥3h−e` by (1); their deficits `h−x` are distinct
nonnegative integers summing to `≤e`, while the three largest
deficits among `j` distinct nonnegative integers sum to at least
`3j−6`, forcing `3j−6 ≤ e`. Hence for `e≥3`,
`ν ≥ γ−+g(g−1)−2j ≥ 2e−2j ≥ 0` if `j≤2`, and
`ν ≥ 2e − 2(e+6)/3 = (4e−12)/3 ≥ 0` if `j≥3`. For `e=1`:
`h≥11`, so `γ−≥(h−1)/2−1≥4` and `j≤2`, giving `ν≥4−4=0`.
For `e=2`: `h≥12` (even, and `h>5e`), so `γ−≥(h−2)/2−1≥4`
and `j≤2` (`j≥3` would force `3=3j−6≤e=2`), giving `ν≥0`.
So **`ν ≥ 0` in all `w≥2` cases** (full detail:
supplement §6). (The excess-inequality
route to this input is **REFUTED** abstractly and not used; see
verification index.)

## 4. Conditional closure given `ν ≥ 0`

Now `B ⊆ [q−h+1, 2h]` nonempty, `Y ⊆ E`, `Y ⊆ [2q−2h, 4h+2]`,
`τ ≤ h` by T4, `k ≥ q−2h > 2`. Write `U=2∧Y`, `S=U+B`,
`extra=|S|−N0 ≥ 0`, slacks `δ±, γ±` from the ranges of `Y,B`,
`slack` their sum (`≥1`). Range loss
`Λ ≤ 3e+2+r−min(slack, e−1)`, `τ ≥ N0+extra−Λ`.

- `slack ≥ e−1`: `Λ ≤ 2e+5`, `h ≥ τ ≥ 5q−11h−9`, `12h ≥ 5q−9`.
- `slack ≤ e−2`, `B` in `R≥2` residue classes mod
  `d=gcd{y−y_1}`: `extra ≥ 2q−4h−4`, giving `21h ≥ 9q−11`.
- `slack ≤ e−2`, `d≥2`, `R=1`: `S` in one class mod `d`, loss
  `≤ (3e+3)/2+2`, giving `19h ≥ 8q−15`.
- Saturation `d=1`: §5 gives `ν+extra ≥ e−3+r−slack`, hence
  `12h ≥ 5q−9`.

## 5. Saturation via Lev / Freiman–Low–Pitman

`extra ≥ |2∧Y|−(2k−3)`. Normalize `Y' = Y−y_1`, diameter `ℓ`,
`gcd(Y')=1`, `k≥3`. Classical theorems (Lev, *Restricted set
addition in groups, I*, J. London Math. Soc. 62 (2000), 27–40,
Theorem 1; Freiman–Low–Pitman, Astérisque 258 (1999), 163–172,
Theorem 1, primary-checked; supplement §8 gives exact statements and
`n` ranges):

- `ℓ ≥ 2k−2 ⇒ |2∧Y| ≥ 5k/2−5`;
- `ℓ ≤ 2k−5 ⇒ |2∧Y| ≥ ℓ+k−2`;
- `ℓ ≥ 2k−4 ⇒ |2∧Y| ≥ (θ+1)k−6`, `θ=(1+√5)/2`.

(The Freiman–Lev bound `|2∧Y| ≥ 3k−7` (conjectured for `k>7`)
is not used; a claimed
proof of it is neither used nor audited here — see supplement §8.) With `k ≥ q−2h`, `ν ≥ 0`, pair diameter
`P = (y_k+y_{k−1})−(y_1+y_2) ≥ 2h+e+5+γ−+γ+` in the small-slack
regime, each branch yields `ν+extra ≥ e−3+r−slack` with margin
(golden branch margin proved in supplement §8 is
`≥(52θ−84)/12>0` by the analytic bound there; low branch margin
`≥ e/4+55/4−r+slack`). ∎

## 6. Assembly and labels

`e>0` gives `12h ≥ 5q−9` (`w≥2`) or `12h ≥ 5q−27` (`w≤1`);
`e≤0` is the boundary alternative. Dichotomy: **PROVEN** modulo
§5 citations, by the supplement. Unconditional-in-`e` `12h≥5q−27`
(still conditional on safe `A`, `|A|≥q+2`, `q≥23`; `A=H` is safe with
`h=0`): **PROVEN** modulo Lev/FLP + Claim A, boundary step analytic,
no finite check ([`claim-c-direct.md`](claim-c-direct.md)); not
Lean-formalized. The finite constant is sharpened to `12h≥5q−12`
(`q≥23`, same Lev/FLP dependence, no finite search,
not Lean-formalized) in
[`sharper-finite-bound.md`](sharper-finite-bound.md). Full boundary
exclusion: **COMPUTATIONALLY
VERIFIED** ([`boundary-exclusion.md`](boundary-exclusion.md)),
purely analytic form **UNRESOLVED**. `4/9`, Lean formalization of
Claims B/C and of the sharper bound, originality, and the full
conjecture: **UNRESOLVED**.
Finite filter evidence (`m=109`: `h≥15` or no example, matching the
general bound at `q=37`; `m=90`: `h≥15` or none) is
**COMPUTATIONALLY VERIFIED** in finite scope only and proves no
general statement.
