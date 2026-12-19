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

## Acknowledgments

This work was motivated by existing research on Erdős Problem #361 and
related subset-sum problems, which it respectfully continues. It is not
presented as competing with, correcting, or surpassing that research.

We thank **Cinna Davis**, whose eventual exact formula for this boundary case
and whose restricted-sum arguments — including the Section 4 restricted-sum
argument, credited here generally while step-level correspondence is still
being verified — helped frame the explicit finite-threshold question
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
restricted-sumset theorems are used in the dichotomy proof.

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
