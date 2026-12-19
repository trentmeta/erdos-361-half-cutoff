# Lean formalization — main theorem `q ≥ 23`

Status: **FORMALLY VERIFIED** (Lean 4.15.0 core, no Mathlib).
AI systems assisted with the formalization; the Lean kernel checked it.
No novelty claim. The `q ≥ 15` computer-assisted extension, finite
ranges, and the `2/5`–`5/12` dichotomy are **not** formalized here
(**COMPUTATIONALLY VERIFIED** / **PROVEN** separately; see `../STATUS.md`).

Main theorem `omission_bound` in `Assembly.lean`: for
`qOf m = (m+2)/3 = ceil(m/3) ≥ 23`, nodup `A ⊆ [1,m]`, `Safe m A`
(no nodup sublist sums to `2m`), `|A| ≥ qOf m + 2`, writing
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

Build (with Lean 4.15.0 on PATH):

```bash
lean Core.lean -o Core.olean
LEAN_PATH=. lean Eq4.lean -o Eq4.olean
LEAN_PATH=. lean W.lean -o W.olean
LEAN_PATH=. lean Assembly.lean
```

Expected: exit 0 and four `#print axioms` lines listing only the
standard axioms above.
