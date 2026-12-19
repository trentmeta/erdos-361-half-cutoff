# Prior art and attribution

Checks dated 2026-12-18. **Originality / priority / first / strongest:
UNRESOLVED, not claimable.** No equivalent explicit finite omission bound
`5h > 2q−3`, explicit `2/5` omission fraction for `H = [floor(2m/3), m]`
(`|H| = q+1`, conditional on `|A| ≥ q+2`), or comparable explicit threshold
was found in the sources opened or searches run. Absence of evidence is not
proof of absence: differently normalised statements, unindexed/private
repositories, and non-English or paywalled literature could still contain an
equivalent or stronger explicit statement. No "first", "strongest known",
unqualified "new", or "improves the literature" claim is made.

This project is a respectful continuation of the work below. It is not
presented as competing with, correcting, or surpassing any of it, and does
not imply collaboration or endorsement.

## Closest prior work

### Cinna Davis — eventual exact formula (prominent credit)

Davis's project (11 Dec 2026) claims the eventual exact maximum
`ceil(m/3)+1` for subsets of `[1,m]` avoiding subset sum `2m`, explicitly
with no effective threshold, no independent review, and no Lean verification
claimed. If correct, it is stronger asymptotically/eventually — eventually
counterexamples do not exist, so every asymptotic omission fraction holds
vacuously — but it does not state an explicit finite omission bound at an
explicit threshold. Davis's restricted-sum arguments, including the
Section 4 restricted-sum argument, are credited generally as framing for
this explicit finite-threshold study; step-level correspondence with any
specific step of the corrected proof is **UNRESOLVED** pending verification,
so no step-level borrowing is asserted and the general credit is not omitted.
Davis supplements opened (proof, review, range, transitions, middle, gaps)
are asymptotic/`o(1)` in the parts read; ChanTinPing antecedents are credited
through Davis's citations, primaries not fully read (see blockers).

### Zhuang, Li, Cai and Yang — arXiv:2612.28414 (17 Dec 2026)

General asymptotic formula `F_c(n) = n·Γ_n(c) + o(n)` with
`F_c(n) ≥ n·Γ_n(c) − 2`; main results claimed Lean-verified by the authors.
**Section 15, Question 3, page 56 — read live 2026-12-18** (abstract page,
HTML full text §15, PDF p. 56 of 105): asks whether
`F_{1/2}(n) = ceil(n/6)+1` holds for all even `n ≥ 32`, crediting Davis's
project with the eventual formula for sufficiently large `n` with no explicit
threshold, and identifying the threshold 32 as the open part if Davis's
formula is correct. Formula stated verified there for even `32 ≤ n ≤ 100`
(value 7 at `n=30`). No explicit omission bound `5h > 2q−3`, `2/5` fraction,
or comparable finite threshold is stated in Question 3 or its immediate
Section 15 context (scoped to that context, not all 105 pages).

### Noga Alon (1987)

Refereed classical result: maximum size of `A ⊆ {1,…,m}` with no subset
summing to `2m` is `(1/3+o(1))m` (J. Number Theory 27, 196–205, Cor. 2.6;
primary PDF opened). Asymptotic only; no explicit threshold, no omission
fraction. Alon's construction interval is essentially `H`.

### Matijasevick — arXiv:2611.17205 (12 Nov 2026)

Asymptotic and inverse results for forbidden subset sums in a linear range,
extending Alon; at `c=1/2` limit points `{1/6, 1/4}`. No exact eventual
formula for this boundary case, explicit threshold, or omission bound found
in the sections read.

### Erdős Problems #361 page and forum — live state 2026-12-18

Live pages read: problem page, forum thread 361, proof-claims page.
Proof expositions 0, comments 4 (latest: StijnC, 17 Oct 2025), proof claims
1 (Principia Math, submitted 23 Jul 2026, non-convergence for `0<c<1` and
exact formula for `c≥1`; latest claim-comment 8 Aug 2026). No December 2026
comment or proof claim appears, so no December 2026 explicit omission bound
is stated there. The problem page links arXiv:2607.21486 and
arXiv:2612.28414.

### This repository's own prior bounds

Finite quarter bound and asymptotic `9/26` bound (`liminf h/|H| ≥ 9/26`,
asymptotic only) are this project's earlier self-published, unrefereed work.
"Existing result" must not imply external validation. The explicit `2/5`
bound improves the constant by `7/130` and adds explicitness within the same
conditional class; it is not stronger than Davis's eventual formula if
correct and is not a literature-priority claim.

## Existing vs. contribution

| Item | Provenance |
|---|---|
| Alon `(1/3+o(1))m` | Existing, refereed, 1987 |
| Matijasevick asymptotic/inverse | Existing, arXiv 12 Nov 2026 |
| Davis eventual exact formula; §4 restricted-sum; supplements | Existing, Davis project 11 Dec 2026, unrefereed, no effective threshold |
| ChanTinPing lower-envelope constructions | Existing antecedent via Davis citations; primary not fully read |
| Zhuang et al. asymptotic formula; §15 Q3 finite question p. 56 | Existing, arXiv 17 Dec 2026; Q3 live-verified 2026-12-18 |
| Quarter bound; `9/26` asymptotic bound | This repository, self-published, unrefereed |
| `5h > 2q−3`, `q ≥ 23` analytic | This project, **PROVEN** by corrected proof, conditional, `2/5` from below |
| Same bound `q ≥ 15`; `5 ≤ q ≤ 14` | **COMPUTATIONALLY VERIFIED** extensions |
| `F(218) = 38` independent recomputation | **COMPUTATIONALLY VERIFIED** |
| Lean main theorem `q≥23` | This project, **FORMALLY VERIFIED** |
| `2/5`–`5/12` dichotomy, `q≥23` | This project, **PROVEN** modulo Lev/FLP; boundary unresolved |
| Originality; unconditional constant `>2/5` | **UNRESOLVED** |

Method ingredients (deficit/complementary pair matchings, Lev/FLP
restricted-sum bounds, subset-sum gap criterion) are known; the specific explicit assembly
was not found elsewhere in the sources checked. Method originality remains
**UNRESOLVED**.

## Remaining prior-art blockers

1. Principia Math / Beyer de Ryke primary PDF and ChanTinPing main/S2–S6:
   located, text not extracted/read in full.
2. Davis supplements not exhaustively opened; Davis §4 step-level
   correspondence unverified.
3. Authenticated GitHub code search, deeper GitLab, Zenodo API, OEIS/clones
   direct queries: only web-search negatives so far.
4. Non-English / paywalled literature and differently normalised explicit
   bounds: unchecked.
5. External mathematical review of the corrected `q ≥ 23` proof and
   dichotomy manuscript: not yet done.

Until these close, the ceiling wording is: an explicit-threshold structural
bound, prior work cited as above, **no claim of novelty, priority, or
strongest known result**.

## AI assistance

AI systems assisted with prior-art checking, proof auditing, computation, and
drafting. Sources actually opened, dates, and inaccessible items are recorded
in the verification reports indexed in
[verification/README.md](verification/README.md).
