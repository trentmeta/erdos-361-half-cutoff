# Erdős #361: the even half-cutoff question

> **Status:** explicit finite omission bound **PROVEN** for `q ≥ 23`
> (corrected proof; nothing in this repository is peer-reviewed) and
> **FORMALLY VERIFIED** in Lean (Claim A only). Unconditional in `e`
> (still conditional on safe `A`, `|A|≥q+2`; `A=H` safe, `h=0`)
> `12h ≥ 5q−27`, `q≥23` (limiting fraction at least `5/12`), **PROVEN**
> modulo cited Lev/Freiman–Low–Pitman (Claim B) together with Claim A;
> the boundary step is analytic and needs no finite check
> ([proof/claim-c-direct.md](proof/claim-c-direct.md)). Claims B/C are
> not Lean-formalized. The [sharper finite bound](proof/sharper-finite-bound.md)
> strengthens `12h ≥ 5q−27` to `12h ≥ 5q−12`, `q≥23`, likewise **PROVEN**
> modulo Lev/FLP + Claim A, with no finite search; it is not
> Lean-formalized and does not change the limiting fraction `5/12`.
> Full boundary exclusion is separately
> **COMPUTATIONALLY VERIFIED** and not needed for the bound.
> Originality **UNRESOLVED** — no claim
> of novelty, priority, first, or strongest known result is made. This work
> does not resolve Erdős Problem #361 or the all-even exact-formula question.
> See [STATUS.md](STATUS.md) for exact labels.

This repository investigates an explicit finite structural restriction on
hypothetical counterexamples in the half-cutoff case of Erdős Problem #361,
as a respectful continuation of existing research (see
[ACKNOWLEDGMENTS.md](ACKNOWLEDGMENTS.md) and [prior-art.md](prior-art.md)).

## The bound

Let `q = ceil(m/3)`, `H = [floor(2m/3), m] ∩ Z`, so `|H| = q+1`. If
`A ⊆ {1, …, m}` has no subset summing to `2m`, `|A| ≥ q+2`, and
`h = |H \ A|`, then for `q ≥ 23`

```
5h > 2q − 3,   equivalently   h ≥ ceil((2q − 2)/5).
```

The omission fraction `h/|H|` therefore has limiting lower-bound constant
`2/5 = 40%`, approached **from below** at finite `q` (denominator `|H| = q+1`,
not `q`). The bound is conditional on `|A| ≥ q+2`, and that hypothesis is
sharp: `A = H` is safe, has `|A| = q+1`, and `h = 0`. So this restricts
hypothetical counterexamples; it does not say every safe set omits ~40% of `H`.

Proof: [proof/corrected-proof.md](proof/corrected-proof.md). The original
draft was **not** a complete standalone proof; the corrected proof documents
every repair (including the equation-(2) endpoint edge `r=2, z=0`, the
`w≥2` strict inequality `l_i ≥ q−h+1`, and the interval-covering gap lemma).

### Verification labels

| Statement | Label |
|---|---|
| `5h > 2q−3`, `q ≥ 23` | **PROVEN** analytically (corrected proof) |
| Same bound, `q ≥ 15` | **COMPUTATIONALLY VERIFIED** (computer-assisted extension) |
| Same bound, `5 ≤ q ≤ 14` | **COMPUTATIONALLY VERIFIED** (exact finite search) |
| Same bound, `q = 4` | **REFUTED** (explicit counterexamples, `m=11,12`) |
| Main theorem in Lean, `q ≥ 23` (`lean/Assembly.lean`, `omission_bound`) | **FORMALLY VERIFIED** (Lean core, standard axioms only) |
| Originality / priority / strongest | **UNRESOLVED** — not claimed |
| Dichotomy (Claim B): `e=5h−2q≤0` or `12h ≥ 5q−27`, `q ≥ 23`, safe `A`, `|A| ≥ q+2` | **PROVEN** modulo Lev/FLP ([proof/claim-b-supplement.md](proof/claim-b-supplement.md); [summary](proof/dichotomy-5-12.md)) |
| Unconditional in `e` (still conditional on safe `A`, `|A|≥q+2`, `q≥23`; `A=H` safe, `h=0`) `12h ≥ 5q−27` (`liminf h/|H| ≥ 5/12`) (Claim C) | **PROVEN** modulo Lev/FLP (Claim B) + Claim A; boundary step analytic, no finite check ([proof/claim-c-direct.md](proof/claim-c-direct.md)); not Lean-formalized |
| Sharper finite bound `12h ≥ 5q−12`, `q ≥ 23` | **PROVEN** modulo Lev/FLP (`w≥2,e>0` branch) + existing lemmas ([proof/sharper-finite-bound.md](proof/sharper-finite-bound.md)); not Lean-formalized, no finite search, conditional on safe `A`, `|A|≥q+2` (`A=H` safe, `h=0`); integer minimum higher than Claim A's at 61 of `q=23..123`, equal at 39, and lower at `q=24` (9 vs 10), so not an improvement where equal or lower |
| Full boundary exclusion `e∈{−2,−1,0}`, all `w`, `q ≥ 23` (stronger; not needed for Claim C) | **COMPUTATIONALLY VERIFIED** (analytic reduction + exact finite filter; [proof/boundary-exclusion.md](proof/boundary-exclusion.md), [expected outputs](verification/boundary-results.md)) |
| `4/9`; purely analytic full exclusion; Lean Claims B/C; sharpness | **UNRESOLVED** |
| Full all-even conjecture | **UNRESOLVED** |

Earlier results in this repository remain, with their own labels: the finite
quarter bound (`QUARTER.md`) and the asymptotic `9/26` bound
(`stability/STABILITY.md`, `liminf h/|H| ≥ 9/26`, asymptotic only,
unrefereed). The explicit `2/5` bound, and the later
`5/12` bound (`12h≥5q−27`, sharpened to `12h≥5q−12`, `q≥23`, modulo
Lev/FLP), are stronger in constant and explicitness within the same
conditional class than this repository's own `9/26` (`2/5 − 9/26 = 7/130`;
`5/12 − 9/26 = 11/156`); that comparison is against this repository's own
prior bound, not a literature-priority claim.

## Prior work and attribution

This project was motivated by, and is a respectful continuation of, existing
research. It is not presented as competing with, correcting, or surpassing
any of it, and it does not imply collaboration with or endorsement by the
researchers cited.

- **Cinna Davis** — eventual exact formula for this boundary case and
  restricted-sum arguments (including the Section 4 restricted-sum argument,
  credited generally only; step-level correspondence is UNRESOLVED and
  Davis §4 is not cited for the saturation step, equation (4)/Lemma T4,
  the jump window, `ν≥0`, or the boundary step).
  Davis's eventual result is stronger asymptotically/eventually if correct,
  with no explicit threshold claimed; the present project concerns explicit
  finite structure.
- **Zhuang, Li, Cai and Yang** (arXiv:2612.28414, 17 Dec 2026) — Section 15,
  Question 3 (page 56) asks whether `F_{1/2}(n) = ceil(n/6)+1` holds for all
  even `n ≥ 32`, crediting Davis's eventual formula and identifying the
  threshold 32 as the open part. Verified live 2026-12-18 (abstract, HTML
  §15, PDF p. 56). No explicit omission bound is stated there.
- **Noga Alon (1987)** — classical refereed asymptotic result
  `(1/3+o(1))m` for this case, with an explicit finite cardinality bound in Cor. 2.6;
  no numerical threshold for the exact formula or structural omission fraction.
- **Matijasevick** (arXiv:2611.17205) and other researchers — asymptotic and
  inverse results providing essential context.
- **Lev; Freiman, Low and Pitman** — classical restricted-sumset theorems
  used in the Claim B saturation step
  ([proof/claim-b-supplement.md](proof/claim-b-supplement.md) §8).
  Davis §4 is not cited for that step (different statement), nor for
  equation (4)/Lemma T4, the jump window, `ν≥0`, or the boundary step.

Existing results are cited as prior work in [prior-art.md](prior-art.md). Any
contribution here is limited to the explicit arguments, verification, and
exposition in this repository, subject to the label stated for each result.

## Computation records (read by run and scope)

Finite computation claims come from separate runs and must not be conflated:

- The earlier draft reported two exact searches agreeing on **93 even
  targets, 32–216**, treating 218 as the next target. That is the draft's
  record; it did not cover 218.
- This repository subsequently assembled **94 even targets, 32–218**, from
  three supporting-run segments (`stability/exact-32-through-218.csv`:
  32–148, 150–178, 180–218).
- `F(218) = 38` has been **independently recomputed**
  (**COMPUTATIONALLY VERIFIED**; `F(218) = 39` is **REFUTED** — 39 is the
  ruled-out counterexample size `q+2` at `m=109`, `q=37`).
- The full 32–218 table as a whole is **UNRESOLVED** as independently
  reproduced evidence pending solver-code audit / independent rerun. Do not
  read "verified through 218" as independently reproduced for every target.

## AI assistance

AI systems assisted with proof auditing, counterexample search, computation,
and drafting. Claims are labelled by actual verification status
(**PROVEN / FORMALLY VERIFIED / COMPUTATIONALLY VERIFIED / CONJECTURED /
UNRESOLVED / REFUTED**), and computational evidence is distinguished from
proof. This note has not been peer-reviewed.

Project direction: Trent ([@trentmeta](https://github.com/trentmeta)).
License: see [LICENSE](LICENSE). Suggested citation: cite the commit or revision you checked.
