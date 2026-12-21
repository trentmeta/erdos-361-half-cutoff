# Verification reports index

Adversarial audit (2026-12-18) and swarm verification, indexed by what each
report actually establishes. Labels: **PROVEN / FORMALLY VERIFIED /
COMPUTATIONALLY VERIFIED / CONJECTURED / UNRESOLVED / REFUTED**. Heuristic
search results prove nothing and are labelled as such. No report claims
novelty, priority, first, or strongest known result.

> **What is and is not in this repository.** The audit/swarm reports
> indexed below are **not** themselves in this repository; this file
> is a historical index of them (provenance, verdicts as recorded at
> the time, and pointers to checker code that is in the repository).
> Statements whose only support is an index entry below — historical
> finite evidence (e.g. the `m=109`/`m=90` filter statements, the
> 32–218 computation table, the `q≥15` computer-assisted extension
> details) and agent-number provenance in the proof files — should
> be read as that historical record, not as independently
> repo-verifiable here. No load-bearing step of Claims A, B, C, or
> full boundary exclusion depends on an indexed report: Claim A is
> in `../proof/corrected-proof.md` (+ Lean, `../lean/README.md`),
> Claim B in `../proof/claim-b-supplement.md`, Claim C in
> `../proof/claim-c-direct.md`, and full boundary exclusion —
> including both analytic reductions and the necessity of every
> checker stage — in `../proof/boundary-exclusion.md` §§0–2, with
> checker code and expected outputs in this directory.

## Corrected proof and final audit

- `../proof/corrected-proof.md` — self-contained analytic proof,
  `5h > 2q−3` for `q ≥ 23` (**PROVEN**), every repair explicit including
  equation-(2) edge `r=2, z=0`; `q ≥ 15` computer-assisted extension given
  separately. Source SHA-256 of the audit original, before the provenance header
  and the presentation repairs noted there:
  `823600bd5b2ff2f5ba7488b7f538b6fdafbb57967412b8555ee25f8c42131ba6`.
- Final audit synthesis — verdict table at audit stage (`q≥23` **PROVEN**,
  `q≥15` and `5≤q≤14` **COMPUTATIONALLY VERIFIED**, `q=4` **REFUTED**;
  Lean/originality then **UNRESOLVED**, Lean since completed below), 13 documented draft errors/gaps, explicit
  counterexamples to relaxations, exact `9/26` comparison. Source SHA-256:
  `6eebd47547816a18a42ae5898be02034cdd9e031722943ef439cf7d2b192c44f`.

## Audit agents (independent, adversarial)

1. Independent derivation — general claim **UNRESOLVED** from scratch (weaker
   `3h+4√h > q` bound **PROVEN**); exact search **COMPUTATIONALLY VERIFIED**
   at `q=37` (`m=109,110,111`) and `13 ≤ m ≤ 63`; no counterexample.
2. Line-by-line proof audit — **PROVEN** after 16 documented repairs; draft
   as written incomplete; no fatal error.
3. Counterexample search — no counterexample under full premises; finite
   scopes **COMPUTATIONALLY VERIFIED**; MILP timeouts **UNRESOLVED**;
   found the `r=2, z=0` derivation edge; counterexamples to relaxations
   only (incl. bound **REFUTED** at `q=4`).
4. Lean (audit stage) — main theorem then **UNRESOLVED**; skeleton
   **FORMALLY VERIFIED**. Superseded by swarm Agents 5/11/14/15 below.
5. Prior art — originality **UNRESOLVED**; Davis eventual formula stronger
   asymptotically if correct; Alon 1987 classical asymptotic.
6. Improvement — threshold `q≥37 → q≥23` analytic **PROVEN**, `q≥15`
   **COMPUTATIONALLY VERIFIED**; `2/5` method-optimal, problem-sharpness
   **UNRESOLVED**.
7. Final referee — adjudicated all of the above, supplied corrected proof,
   reran exact checks; recommendation: external review before any
   novelty-adjacent language.

## Swarm agents (past `2/5`, prior-art completion, computation)

- Truncated sumset (Agent 1) — Lemma T4 **PROVEN** with sharp loss;
  conditional `5/12` / `7/17` / `4/9` implications; unconditional `>2/5`
  **UNRESOLVED**; size/range-only improvement **REFUTED**.
- T4 independent verifier (Agent 7a) — T4 re-proved with explicit
  hypotheses, separate checker (710,805 brute-force pairs + random large
  cases, finite scope **COMPUTATIONALLY VERIFIED**); exact-constant errors
  **REFUTED** and repaired (`17h ≥ 7q−8`, loss `≤3e+4`); premises for
  `e>0` **UNRESOLVED**.
- Extremal search (Agent 3) — `2/5` plausibly method-optimal only,
  sharpness **UNRESOLVED**; exact small-`m` emptiness and necessary-filter
  finite statements **COMPUTATIONALLY VERIFIED** in stated scopes
  (e.g. `m=109` forces `h≥16` or no example; `m=90` forces `h≥15` or none);
  annealing heuristic only, no candidate example.
- Prior-art completion (Agents 4 + 8) — gate narrowed, not closed;
  originality **UNRESOLVED**; Davis/Alon/Matijasevick/Zhuang opened and
  credited; blockers listed in `../prior-art.md`.
- Live check (2026-12-18) — Zhuang §15 Question 3 p. 56 read live
  (abstract, HTML §15, PDF p. 56): exact-formula threshold question, Davis
  credited, no explicit omission bound there. Erdős Problems #361 live:
  comments 4, proof claims 1, no December 2026 claim/comment.
- Computation reconciliation (Agent 6) — 32–216 draft vs 32–218 repository
  table are separate runs; `F(218)=38` **COMPUTATIONALLY VERIFIED**
  independently, `F(218)=39` **REFUTED**, full 32–218 table **UNRESOLVED**
  as independently reproduced pending solver-code audit / rerun.

- Lean completion (Agents 5, 11, 14, 15) — Lemma 1 + equations (1)–(3),
  §4 + equation (4), `s` + `w≥2`/`w=1`, `w=0` + assembly + statement
  port: main theorem `q≥23` **FORMALLY VERIFIED** end to end
  (`../lean/`, referee rerun exit 0, standard axioms only). Agent 14
  documented a presentation error in corrected proof §6 (`w=1,p=3,h=5,
  x=6`) and formalized the repair; the manuscript has adopted that split (§6).
- Jump verifier (Agent 10) — J1 **PROVEN** after quantifier repair;
  two-matching recovery **REFUTED**; conditional recovery exact
  constants **PROVEN**; saturation closed via Lev/Freiman–Low–Pitman
  conditional on joint input; Davis §4 citation for that step
  **REFUTED**. Checker: `checkers/verify_jump_independent.py`.
- Joint lemma (Agent 12) — `j>0 ⇒ F>0` **PROVEN** as inequality;
  Stanchescu route (slides only, primary unread) later retired.
- `w≤1` (Agent 13) — `12h≥5q−27` **PROVEN**. Checker:
  `checkers/check_w01.py`.
- Excess (Agent 16) — excess inequality **REFUTED** abstractly;
  `σ_G≤2h−l_w`, `ν≥0` in `j=0` **PROVEN**. Checker:
  `checkers/check_excess.py`. Its assembly via `F>0` in large-slack
  regime was **REFUTED as stated** by final referee and replaced by
  `ν≥0` in both jump cases; dichotomy `e≤0` or `12h≥5q−27`
  **PROVEN** modulo Lev/FLP (supplement below).
  Boundary then **UNRESOLVED**; see Claim C / full exclusion below.
- Claim B supplement + direct Claim C (2026-12-19) — the compressed
  dichotomy summary alone was **UNRESOLVED** as a standalone proof
  (asserted steps absent); [`../proof/claim-b-supplement.md`](../proof/claim-b-supplement.md)
  supplies every step (incl. jump-entry `≥h−e` correction), Claim B
  **PROVEN** modulo Lev/FLP. [`../proof/claim-c-direct.md`](../proof/claim-c-direct.md):
  violating boundary parameters need `h≥46/51/56`, analytic
  exclusion from `h≥43` in all `w` regimes, so Claim C
  `12h≥5q−27` is **PROVEN** modulo Claim B (Lev/FLP) + Claim A with
  **no finite boundary checks**; not Lean-formalized (Lean = Claim A
  only, [`../lean/README.md`](../lean/README.md)).
- Full boundary exclusion (2026-12-19) — stronger statement,
  `e∈{−2,−1,0}`, `q≥23`, all `w`: analytic reductions proved in
  [`../proof/boundary-exclusion.md`](../proof/boundary-exclusion.md)
  §§0–2 (`w≥2` to 18 `(m,h)` cases, `e=−2` analytic; `w≤1` to
  `h≤24` finite remainder; filter/stage necessity proved there)
  + exact necessary-condition filter, zero survivors:
  **COMPUTATIONALLY VERIFIED** (computer-assisted). **Not** needed
  for Claim C; purely analytic form **UNRESOLVED**. Checkers
  `checkers/boundary_filter.cpp`, `checkers/boundary_verify2.cpp`,
  `checkers/check_boundary_w01.py`; rerun commands and expected
  outputs in [`boundary-results.md`](boundary-results.md). All three
  rerun in full more than once; outputs/node counts matched.
- Filter verifier (Agent 9) — Agent 3 filter logic **PROVEN**,
  target zeros **COMPUTATIONALLY VERIFIED** by independent code;
  Agent 6 `F(218)` logic **PROVEN**, `F(218)=38`
  **COMPUTATIONALLY VERIFIED**. Reproduction: compile
  `checkers/c_enumeration.cpp` (`g++ -O3 -march=native -std=c++17`),
  run `--h 0..38` (all NONE; ~2,574 CPU-seconds recorded), plus
  `checkers/verify_independent.py`.

## Not yet verified / not ready

- External mathematical review of Claims A/B/C: **UNRESOLVED** (a
  read-only AI audit reproduced the Claim A Lean build and the finite
  boundary checker runs; that is not peer review).
- Lean formalization of Claims B/C / `q≥15` extension: **UNRESOLVED**
  (Lean covers Claim A only).
- Davis §4: general credit only, not cited for saturation/eq. (4)/
  T4/jump/`ν≥0`/boundary.
- Full 32–218 table independent reproduction: **UNRESOLVED**.
- Purely analytic boundary exclusion; `4/9`; `5/12` sharpness: **UNRESOLVED**.
- Prior-art gate closure: **UNRESOLVED** (narrowed 2026-12-19:
  Principia/ChanTinPing/Davis primaries read in stated scope;
  Beyer/Henriksson artifacts pinned, primaries unread; DataCite
  title queries, OEIS quoted-phrase searches, and exact-value
  searches run, no equivalent found; authenticated GitHub code
  search, direct Zenodo/GitLab API (403/blocked), OEIS
  values/clones, non-English/paywalled still unchecked). See
  [`../prior-art.md`](../prior-art.md),
  [`../ACKNOWLEDGMENTS.md`](../ACKNOWLEDGMENTS.md),
  [`../STATUS.md`](../STATUS.md).

AI systems assisted with all of the above; each report records its own
inputs, code, reruns, and stop rules.
