# Prior art and attribution

Checks dated 2026-12-18, narrowed 2026-12-19. **Originality / priority / first / strongest:
UNRESOLVED, not claimable.** No equivalent explicit finite omission bound
`5h > 2q−3`, explicit `2/5` omission fraction for `H = [floor(2m/3), m]`
(`|H| = q+1`, conditional on `|A| ≥ q+2`), or comparable explicit threshold
or the `5/12` dichotomy/unconditional-in-`e` bound (`12h≥5q−27`,
sharpened to `12h≥5q−12`, still conditional on safe `A`, `|A|≥q+2`,
`q≥23`) below, was found in the
sources opened or searches run. Absence of evidence is not
proof of absence: differently normalized statements, unindexed/private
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
are asymptotic/`o(1)` in the parts read. On 2026-12-19 the Principia
and ChanTinPing primaries and Davis proof/review/supplements (stated
scope) were read: no equivalent explicit bound or dichotomy was
found, and Davis §4 is general credit only, not a citation for
saturation, equation (4)/T4, the jump window, `ν≥0`, or the boundary
step (see blockers for what remains unchecked).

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
primary PDF opened). Cor. 2.6 also supplies a finite cardinality bound for `m≥2`, but no numerical threshold for the exact formula or structural omission fraction. Alon's construction interval is essentially `H`.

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
bound (later `5/12`, finite constant `12h≥5q−12`, modulo Lev/FLP)
improves on this repository's own `9/26` constant (`2/5−9/26=7/130`) and
adds explicitness within the same conditional class; it is not stronger
than Davis's eventual formula if correct and is not a literature-priority
claim.

## Existing vs. contribution

| Item | Provenance |
|---|---|
| Alon `(1/3+o(1))m` | Existing, refereed, 1987 |
| Matijasevick asymptotic/inverse | Existing, arXiv 12 Nov 2026 |
| Davis eventual exact formula; §4 restricted-sum; supplements | Existing, Davis project 11 Dec 2026, unrefereed, no effective threshold |
| ChanTinPing lower-envelope constructions | Existing antecedent; primary read 2026-12-19 (stated scope), no equivalent bound found |
| Zhuang et al. asymptotic formula; §15 Q3 finite question p. 56 | Existing, arXiv 17 Dec 2026; Q3 live-verified 2026-12-18 |
| Quarter bound; `9/26` asymptotic bound | This repository, self-published, unrefereed |
| `5h > 2q−3`, `q ≥ 23` analytic | This project, **PROVEN** by corrected proof, conditional, `2/5` from below |
| Same bound `q ≥ 15`; `5 ≤ q ≤ 14` | **COMPUTATIONALLY VERIFIED** extensions |
| `F(218) = 38` independent recomputation | **COMPUTATIONALLY VERIFIED** |
| Lean main theorem `q≥23` | This project, **FORMALLY VERIFIED** |
| `2/5`–`5/12` dichotomy (Claim B), `q≥23`, safe `A`, `|A|≥q+2` | This project, **PROVEN** modulo Lev/FLP ([proof/claim-b-supplement.md](proof/claim-b-supplement.md)); not Lean-formalized |
| Unconditional in `e` (still conditional on safe `A`, `|A|≥q+2`, `q≥23`; `A=H` safe, `h=0`) `12h≥5q−27` (Claim C) | This project, **PROVEN** modulo Lev/FLP (Claim B) + Claim A; boundary step analytic, no finite check ([proof/claim-c-direct.md](proof/claim-c-direct.md)); not Lean-formalized |
| Sharper finite bound `12h≥5q−12`, `q≥23`, safe `A`, `|A|≥q+2` | This project, **PROVEN** modulo Lev/FLP (Claim B) + Claim A; no finite search; not Lean-formalized; integer minimum higher than Claim A's at 61 of `q=23..123`, equal at 39, and lower at `q=24` (9 vs 10), so not an improvement where equal or lower ([proof/sharper-finite-bound.md](proof/sharper-finite-bound.md)) |
| Full boundary exclusion `e∈{−2,−1,0}`, `q≥23` | This project, **COMPUTATIONALLY VERIFIED** (computer-assisted; stronger than Claim C, not needed for it) |
| Originality | **UNRESOLVED** (gate narrowed 2026-12-19: Principia/ChanTinPing/Davis primaries read, DataCite title queries and OEIS quoted-phrase searches run, exact-value searches run, no equivalent found; Beyer de Ryke full text, Henriksson primary, authenticated GitHub code search, direct Zenodo/GitLab API, OEIS values/clones still unchecked — see blockers) |

Method ingredients (deficit/complementary pair matchings, Lev/FLP
restricted-sum bounds, subset-sum gap criterion) are known; the specific explicit assembly
was not found elsewhere in the sources checked. Method originality remains
**UNRESOLVED**.

## Remaining prior-art blockers

1. Beyer de Ryke’s [actual draft](https://drive.google.com/file/d/1ltZiJN3Z4CFcrjWuLHKrxjBtLqAvq4pA/view) was inaccessible in the audit. The GitHub file named `basile7_1.pdf` is a Principia-authored response, not Beyer’s primary text. The Henriksson v1.1 artifact (8 Dec 2026) is pinned but its primary text remains unchecked in this audit; no claim about its contents is made here. The Principia and ChanTinPing checks remain limited to their stated scope.
2. Davis supplements not exhaustively opened beyond stated scope;
   Davis §4 credited generally only.
3. Authenticated GitHub code search: not done. Direct Zenodo
   records API: attempted 2026-12-19, HTTP 403, not done; direct
   GitLab API: blocked in the fetch tool, not done (web-search
   negative only). Partial cover the same day: DataCite title
   queries (`"Erdos 361"`: 0 records; `"forbidden subset sums"`:
   2, incl. a dated Zenodo Lev-line record, abstract with no
   omission bound) and direct OEIS quoted-phrase searches
   (`"Erdos 361"`, `"subset summing to 2n"`: no results; no
   relevant sequence located). OEIS values/clones and full
   Zenodo/GitLab coverage remain unchecked; metadata/search
   negatives are not proof of absence. Exact-value searches for
   `5h>2q−3`, `12h≥5q−27`, `12h≥5q−9`, `F(218)=38` and normalized
   variants (2026-12-19) found no equivalent outside this
   project; search-engine negatives only.
4. Non-English / paywalled literature and differently normalized
   explicit bounds: unchecked.
5. A read-only AI audit at `bbae266` reproduced the Claim A Lean build and
   finite boundary checker runs then present; that is not independent human
   review, which remains **UNRESOLVED**, and it does not cover later changes
   (including the sharper bound) unless re-run. Repeat the prior-art search
   (including for `12h≥5q−12`) before any announcement.

Until these close, the ceiling wording is: explicit-threshold
structural bounds (`5h>2q−3` PROVEN + Lean; `12h≥5q−27`, sharpened to
`12h≥5q−12`, PROVEN modulo Lev/FLP, not Lean; full boundary exclusion
COMPUTATIONALLY VERIFIED), conditional on safe `A`, `|A|≥q+2`, prior work
cited as above, originality **UNRESOLVED**, **no claim of novelty,
priority, or strongest known result**.

## AI assistance

AI systems assisted with prior-art checking, proof auditing, computation, and
drafting. Sources actually opened, dates, and inaccessible items are recorded
in the verification reports indexed in
[verification/README.md](verification/README.md).
