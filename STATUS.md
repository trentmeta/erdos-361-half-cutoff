# Status and verification labels

Date of this status: 2026-12-18. Labels used throughout this repository:
**PROVEN / FORMALLY VERIFIED / COMPUTATIONALLY VERIFIED / CONJECTURED /
UNRESOLVED / REFUTED**. Computational evidence is never presented as general
proof except where an analytic reduction plus exhaustive finite enumeration
explicitly makes an extension computer-assisted. Nothing here has been
peer-reviewed. No novelty, priority, first, or strongest-known claim is made.

## Main bound

`q = ceil(m/3)`, `H = [floor(2m/3), m]`, `|H| = q+1`, `A ⊆ {1,…,m}` safe
(no subset sums to `2m`), `|A| ≥ q+2`, `h = |H \ A|`.

| Statement | Label |
|---|---|
| `5h > 2q−3` ⟺ `h ≥ ceil((2q−2)/5)`, `q ≥ 23` (hence frozen `q ≥ 37`) | **PROVEN** analytically, corrected proof |
| Same bound, `q ≥ 15` | **COMPUTATIONALLY VERIFIED**, computer-assisted extension |
| Same bound, `5 ≤ q ≤ 14` | **COMPUTATIONALLY VERIFIED**, exact finite search |
| Same bound, `q = 4` | **REFUTED**: `m=11, A=[2,6,7,8,10,11], h=1`; `m=12, A=[2,6,8,9,11,12], h=1` |
| Original draft as written | Not a complete standalone proof; repairs documented in corrected proof |
| Multiples-of-three second bound | **PROVEN** after restating `|A| ≥ q+2` and counting details |
| Main theorem in Lean, `q ≥ 23` | **FORMALLY VERIFIED** (`lean/Assembly.lean`, `omission_bound`; Lean 4.15.0 core, no Mathlib, standard axioms only, zero `sorry`/`admit`/custom axioms) |
| Originality / first / strongest known | **UNRESOLVED**, not claimable |
| Full all-even conjecture / exact formula for all even `n ≥ 32` | **UNRESOLVED** |

The `2/5` constant is approached from below (`h/|H|`, denominator `q+1`) and
is conditional on `|A| ≥ q+2` (sharp: `A = H`, `h = 0`). `2/5` is optimal
for the untruncated proof method; problem-sharpness is **UNRESOLVED** and
finite evidence suggests it is only method-optimal (see verification index).

## Past `2/5`: dichotomy proven, boundary unresolved

| Statement | Label |
|---|---|
| Dichotomy `q≥23`: `e=5h−2q≤0` or `12h≥5q−27` | **PROVEN** modulo cited Lev/Freiman–Low–Pitman (`proof/dichotomy-5-12.md`) |
| `w≥2, e>0 ⇒ 12h≥5q−9`; `w≤1, e>0 ⇒ 12h≥5q−27` | **PROVEN** (same basis) |
| Joint input `ν≥0` in `w≥2` (both jump cases) | **PROVEN** |
| Excess inequality route to joint input | **REFUTED** abstractly; not used |
| Truncated equation (4), Lemma T4 exact form | **PROVEN** (explicit hypotheses; independently verified) |
| Density/size/range-only improvement past T4 loss | **REFUTED** (top-interval AP examples attain the loss) |
| Unconditional constant `> 2/5`; boundary `e∈{−2,−1,0}` exclusion; `4/9` | **UNRESOLVED** |
| Lean formalization of dichotomy | **UNRESOLVED** (not attempted) |

Exact-constant corrections are part of the record: actual-range loss
`≤3e+2` as first stated was **REFUTED** and repaired to `≤3e+4`
(conditional `17h≥7q−8`, not `7q−6`); bottom-AP loss-0 claim was
**REFUTED** and repaired (loss 0 iff `N₀≤q−r`). One assembly citation
via the `F>0` criterion in the large-slack regime was **REFUTED as
stated** and replaced by the stronger `ν≥0` proof; constants unchanged.
Stanchescu Freiman `3k−4` is not used in the final proof.

## Finite computation (separate runs, do not conflate)

| Statement | Label |
|---|---|
| Draft's two exact searches, 93 even targets 32–216, as reported | **UNRESOLVED** as independently reproducible evidence (no code/results archived for those searches) |
| Repository table, 94 even targets 32–218, three supporting-run segments | **UNRESOLVED** as a whole pending solver-code audit / independent rerun |
| `F(218) = 38` (no safe 39-set at `m=109`; interval `[72,109]` safe) | **COMPUTATIONALLY VERIFIED** independently |
| `F(218) = 39` | **REFUTED** (39 = `q+2`, the ruled-out counterexample size) |
| Omission bound at `m=109` (`h ≥ 15` for safe 39-set) | **PROVEN** analytically; also **COMPUTATIONALLY VERIFIED** (`h ≤ 14` enumeration) |
| Full 32–216 exact maxima independently rerun | **UNRESOLVED** (not rerun) |

Safe wording: "The draft reported exact searches through 216; the repository
table subsequently assembled coverage through 218 from three supporting runs.
`F(218)=38` has been independently recomputed. The full 32–218 table awaits
solver-code audit / independent rerun." Do not say the draft verified 218.

## Prior results in this repository

| Statement | Label |
|---|---|
| Finite quarter bound `|H\A| ≥ ceil(|H|/4)`, even `n=2m ≥ 32` (`QUARTER.md`) | As stated there; superseded in constant by the `2/5` bound for `q ≥ 23` |
| Asymptotic `liminf h/|H| ≥ 9/26` (`stability/STABILITY.md`, `stability/THIRD.md`) | Asymptotic only, unrefereed, correctness not externally audited; not a finite bound |

Comparison, same conditional class and denominator: `2/5 − 9/26 = 7/130`
(≈5.385 percentage points), ratio `52/45`. Stronger in constant and
explicitness than this repository's own `9/26`; not stronger than Davis's
eventual exact formula if correct; not a literature-priority claim.

## Attribution status

Davis (eventual formula; Section 4 restricted-sum generally, not cited
for the saturation step), Zhuang–Li–Cai–Yang §15 Question 3 p. 56
(live-verified 2026-12-18), Alon (1987), Matijasevick, and Lev /
Freiman–Low–Pitman (restricted-sumset theorems) are credited in [ACKNOWLEDGMENTS.md](ACKNOWLEDGMENTS.md) and
[prior-art.md](prior-art.md). Davis §4 step-level correspondence:
**UNRESOLVED** pending proof-agent verification — cite generally only.
Prior-art gate: narrowed, not closed; originality **UNRESOLVED**.

## AI assistance

AI systems assisted with proof auditing, counterexample search, computation,
and drafting. Independent adversarial audit and swarm verification reports
are indexed in [verification/README.md](verification/README.md).
