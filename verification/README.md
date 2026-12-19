# Verification reports index

Adversarial audit (2026-12-18) and swarm verification, indexed by what each
report actually establishes. Labels: **PROVEN / FORMALLY VERIFIED /
COMPUTATIONALLY VERIFIED / CONJECTURED / UNRESOLVED / REFUTED**. Heuristic
search results prove nothing and are labelled as such. No report claims
novelty, priority, first, or strongest known result.

## Corrected proof and final audit

- `../proof/corrected-proof.md` — self-contained analytic proof,
  `5h > 2q−3` for `q ≥ 23` (**PROVEN**), every repair explicit including
  equation-(2) edge `r=2, z=0`; `q ≥ 15` computer-assisted extension given
  separately. Source SHA-256 before provenance header:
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
  x=6`) and formalized the repair; manuscript should adopt that split.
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
  **PROVEN** modulo Lev/FLP (`../proof/dichotomy-5-12.md`).
  Unconditional constant `>2/5` **UNRESOLVED** (boundary `e∈{−2,−1,0}`).
- Filter verifier (Agent 9) — Agent 3 filter logic **PROVEN**,
  target zeros **COMPUTATIONALLY VERIFIED** by independent code;
  Agent 6 `F(218)` logic **PROVEN**, `F(218)=38`
  **COMPUTATIONALLY VERIFIED**. Reproduction: compile
  `checkers/c_enumeration.cpp` (`g++ -O3 -march=native -std=c++17`),
  run `--h 0..38` (all NONE; ~2,574 CPU-seconds recorded), plus
  `checkers/verify_independent.py`.

## Not yet verified / not ready

- External mathematical review of the corrected proof: **UNRESOLVED**.
- Lean formalization of dichotomy / `q≥15` extension: **UNRESOLVED**.
- Davis §4 step-level correspondence: **UNRESOLVED** (general credit only).
- Full 32–218 table independent reproduction: **UNRESOLVED**.
- Unconditional constant past `2/5`: **UNRESOLVED** (blocker: boundary
  `e∈{−2,−1,0}` exclusion or construction).
- Prior-art gate closure (Principia/ChanTinPing primaries, authenticated
  code search, OEIS/clones, non-English/paywalled): **UNRESOLVED**.

AI systems assisted with all of the above; each report records its own
inputs, code, reruns, and stop rules.
