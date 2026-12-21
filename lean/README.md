# Lean formalization — Claim A only (`q ≥ 23`)

Status: Claim A is **FORMALLY VERIFIED** (Lean 4.15.0 core, no
Mathlib). AI systems assisted with the formalization; the Lean
kernel checked it. No novelty, priority, first, or strongest-known
claim is made; originality is **UNRESOLVED** (see
[`../prior-art.md`](../prior-art.md)). This is a respectful
continuation of existing Erdős #361 research; Cinna Davis's
eventual exact formula and restricted-sum work are credited
prominently, generally, in [`../ACKNOWLEDGMENTS.md`](../ACKNOWLEDGMENTS.md)
(Davis §4 is not cited for the saturation step, equation (4)/Lemma
T4, the jump window, `ν≥0`, or the boundary step); Zhuang–Li–Cai–Yang
§15 Question 3 p. 56, Alon (1987), Matijasevick, Lev, and
Freiman–Low–Pitman are credited there and in the proof files. No
collaboration or endorsement is implied.

**Scope — exactly what is and is not in Lean:**

All bounds below are conditional on safe `A`, `|A|≥q+2`, `q≥23` (`A=H` safe, `h=0`), except the separately labelled `q≥15` computer-assisted extension.

- **Claim A** (`5h>2q−3`, `q≥23`): **PROVEN**
  ([`../proof/corrected-proof.md`](../proof/corrected-proof.md))
  and **FORMALLY VERIFIED** here. This is the only claim the Lean
  files formalize.
- **Claim B** (dichotomy branch `e>0 ⇒ 12h≥5q−27`, `12h≥5q−9` if
  `w≥2`): **PROVEN** modulo the cited classical Lev /
  Freiman–Low–Pitman theorems
  ([`../proof/claim-b-supplement.md`](../proof/claim-b-supplement.md),
  summary [`../proof/dichotomy-5-12.md`](../proof/dichotomy-5-12.md)).
  **Not** Lean-formalized.
- **Claim C** (unconditional in `e` `12h≥5q−27`, `q≥23`,
  `liminf h/|H|≥5/12`): **PROVEN** modulo Claim B (Lev/FLP)
  together with Claim A; the boundary step is analytic and needs
  no finite check
  ([`../proof/claim-c-direct.md`](../proof/claim-c-direct.md)).
  **Not** Lean-formalized; "Lean-verified 5/12" is not justified.
- **Sharper finite bound** (`12h≥5q−12`, `q≥23`): **PROVEN** modulo
  Claim B (Lev/FLP) + Claim A ([`../proof/sharper-finite-bound.md`](../proof/sharper-finite-bound.md)). **Not** Lean-formalized.
- **Full boundary exclusion** (`e∈{−2,−1,0}` impossible, all `w`,
  `q≥23`; stronger than Claim C, not needed for it):
  **COMPUTATIONALLY VERIFIED** (analytic reductions plus exact
  finite stages,
  [`../proof/boundary-exclusion.md`](../proof/boundary-exclusion.md)).
  **Not** Lean-formalized, and not purely analytic
  (**UNRESOLVED** in purely analytic form).
- The `q≥15` computer-assisted extension and finite-range
  computations are likewise **not** formalized here.

Lean formalization of Claims B/C and of the sharper `12h≥5q−12`
bound, `4/9`, sharpness of `5/12`, originality, independent human
review (an AI audit is not human review; see STATUS.md), and the full
conjecture remain **UNRESOLVED**. See
[`../STATUS.md`](../STATUS.md) for the full label table.

Main theorem `omission_bound` in `Assembly.lean`: for
`qOf m = (m+2)/3 = ceil(m/3) ≥ 23`, nodup `A ⊆ [1,m]`, `Safe m A`
(no duplicate-free list of elements of `A` sums to `2m`), `|A| ≥ qOf m + 2`, writing
`h = |H ∖ A|` for `H = [floor(2m/3), m]`:

```
2·qOf m − 3 < 5h   and   ceil((2·qOf m − 2)/5) ≤ h.
```

Files: `Core.lean` (Lemma 1, equations (1)–(3) incl. `r=2,z=0` edge),
`Eq4.lean` (§4 infrastructure, equation (4)), `W.lean` (`s` existence,
`w≥2`/`w=1` cases), `Assembly.lean` (`w=0` gap case, assembly,
statement port). Zero `sorry`/`admit`/custom axioms in proved material
(words occur only in header comments); `#print axioms` shows only
`propext, Classical.choice, Quot.sound`.

Build (with Lean 4.15.0 on PATH, run from this `lean/` directory):

```bash
lean Core.lean -o Core.olean
LEAN_PATH=. lean Eq4.lean -o Eq4.olean
LEAN_PATH=. lean W.lean -o W.olean
LEAN_PATH=. lean Assembly.lean
```

Expected: exit 0 and axiom reports for multiple lemmas. The report for
`Erdos361Assembly.omission_bound` lists exactly the standard axioms above.
