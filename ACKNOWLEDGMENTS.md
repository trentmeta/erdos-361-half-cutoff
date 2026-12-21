# Research motivation and acknowledgments

## Research motivation

This project investigates an explicit finite-threshold question arising from
Erdős Problem #361 in the half-cutoff case. For `q = ceil(m/3)` and
`H = [floor(2m/3), m]`, with `|H| = q+1`, it studies how many elements of `H`
must be omitted by a subset `A ⊆ {1, …, m}` that has no subset summing to
`2m` and satisfies `|A| ≥ q+2`. Writing `h = |H \ A|`, the central bound is

```
5h > 2q − 3,   equivalently   h ≥ ceil((2q − 2)/5)   (q ≥ 23, PROVEN).
```

The constant `2/5` is a limiting lower-bound constant, approached from below;
the finite statement includes the rounding above, the denominator is
`|H| = q+1`, and the bound is conditional on `|A| ≥ q+2`. The aim is an
explicit structural restriction on hypothetical counterexamples, not a
resolution of the general conjecture or of the all-even exact-formula
question.

Claim A is also FORMALLY VERIFIED in Lean (`q≥23`). Claims B/C
(`12h≥5q−27`, sharpened to `12h≥5q−12`, `q≥23`, conditional on safe `A`,
`|A|≥q+2`) are PROVEN modulo the cited Lev/Freiman–Low–Pitman theorems
together with Claim A, boundary step analytic, and are not
Lean-formalized. The sharper bound's integer minimum is higher than
Claim A's at 61 of `q=23..123`, equal at 39, and lower at `q=24`
(9 vs 10), so it is not an improvement where equal or lower. Full
boundary exclusion (`e∈{−2,−1,0}`) is separately COMPUTATIONALLY
VERIFIED and not needed for Claim C. The premise `|A|≥q+2` is sharp:
`A=H` is safe with `h=0`. Originality is UNRESOLVED. See STATUS.md for
exact labels.

## Acknowledgments

This work was motivated by existing research on Erdős Problem #361 and
related subset-sum problems, which it respectfully continues. It is not
presented as competing with, correcting, or surpassing that research.

We thank **Cinna Davis**, whose eventual exact formula for this boundary case
and whose restricted-sum arguments — including the Section 4 restricted-sum
argument, credited here generally only, with step-level correspondence
UNRESOLVED, and not cited for the saturation step or the other steps
listed in STATUS.md — helped frame the explicit finite-threshold question
investigated here. Davis's eventual formula is stronger
asymptotically/eventually if correct and is stated without an explicit
threshold, independent review, or Lean verification; the present project
concerns explicit finite structure and does not claim to supersede that
result.

We also thank **Zhuang, Li, Cai and Yang**, whose Section 15, Question 3
(page 56 of arXiv:2612.28414) poses the finite exact-formula question —
whether `F_{1/2}(n) = ceil(n/6)+1` holds for all even `n ≥ 32` — in the form
relevant to this project, crediting Davis's eventual formula there;
**Noga Alon**, whose 1987 work established the classical asymptotic result
`(1/3+o(1))m` for this case; and **Matijasevick** and other researchers
whose asymptotic and inverse results provide essential context; and
**Lev** and **Freiman, Low and Pitman**, whose classical
restricted-sumset theorems are cited in the Claim B saturation step
(Davis §4 is not cited for that step, equation (4)/Lemma T4, the jump
window, `ν≥0`, or the boundary step).

Existing results are cited as prior work (see [prior-art.md](prior-art.md)).
Any contribution claimed here is limited to the explicit arguments,
verification, and exposition in this repository, subject to the verification
status stated for each result in [STATUS.md](STATUS.md). No claim of
novelty, priority, first, or strongest known result is made. This project is
independent and does not imply collaboration with or endorsement by the
researchers cited above.

AI systems assisted with proof auditing, counterexample search, computation,
and drafting. Mathematical claims are labelled by verification status, and
computational evidence is distinguished from proof. This work has not been
peer-reviewed.
