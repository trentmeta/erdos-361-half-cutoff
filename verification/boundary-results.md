# Boundary checkers — rerun instructions and expected outputs

Scope: the **full boundary exclusion** only
([`../proof/boundary-exclusion.md`](../proof/boundary-exclusion.md),
**COMPUTATIONALLY VERIFIED**, computer-assisted). These finite
checks are **not** needed for Claim C
([`../proof/claim-c-direct.md`](../proof/claim-c-direct.md)), whose
boundary step is analytic. A purely analytic full exclusion is
**UNRESOLVED**. No novelty claim; originality **UNRESOLVED**.
AI systems assisted with the computation and drafting.

All commands run from the repository root. No node cap or timeout
was approached or used as an exclusion in the recorded runs; a
capped/timed-out run would be **UNRESOLVED**, not an exclusion.

## `w≥2`: 18 finite cases, two implementations

Compile:

```bash
g++ -O3 -std=c++17 -o /tmp/boundary_filter verification/checkers/boundary_filter.cpp
g++ -O3 -std=c++17 -o /tmp/boundary_verify2 verification/checkers/boundary_verify2.cpp
```

Run each binary on all 18 `(m,h)` pairs left by the analytic
reduction (`e=−2` is excluded analytically and needs no case):

```bash
set -e
for pair in "69 9" "68 9" "67 9" "83 11" "82 11" "97 13" \
            "75 10" "74 10" "73 10" "90 12" "89 12" "88 12" \
            "105 14" "104 14" "103 14" "119 16" "118 16" "133 18"; do
  /tmp/boundary_filter $pair
  /tmp/boundary_verify2 $pair
done
```

For these C++ checks, exit 0 means completed with zero survivors; exit 1 means survivors require investigation, exit 2 means invalid input, and exit 3 means a filter reached its node cap (case UNRESOLVED, not an exclusion). Any externally imposed timeout leaves the case unresolved.

Expected: every line reports `survivors=0` (filter also
`capped=0`). Recorded node counts: filter total 28,842,144 nodes
over the 18 cases, largest `(133,18)` 11,923,559; independent
verify2 largest `(133,18)` 558,605,272 nodes. Node counts matched
across the original run and two independent reruns (2026-12-19);
times vary by machine and are not part of the claim.

## `w≤1`: finite remainder

```bash
python3 verification/checkers/check_boundary_w01.py
```

Expected final lines:

```
TOTAL final_survivors=0
ALL CHECKS PASS
```

Recorded: zero final survivors for every parameter pair and every
`r∈{0,1,2}`; 970,322 C-filter nodes across stages; output identical
across reruns (2026-12-19).

## Lean (Claim A only)

Build instructions and expected output (exit 0, `#print axioms`
listing only `propext, Classical.choice, Quot.sound`) are in
[`../lean/README.md`](../lean/README.md). Claims B and C are not
Lean-formalized.
