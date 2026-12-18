# Erdős 361: verified even targets 32–218, and a stronger explicit omission condition

## Finite computation

The 19 intervening targets 180, 182, …, 216 are now closed in this run. Combined with the earlier verified ranges and the 218 spot check, that gives a **contiguous run of 94 even targets from 32 through 218** for the half-cutoff formula:

```text
F(2m) = ceil(2m/6) + 1.
```

Here F(2m) is the largest size of a subset of {1,…,m} having no subset of distinct values with sum 2m. The standard interval H=[floor(2m/3),m] avoids the target and has this size. The search rules out one more selected element, which also rules out every larger avoiding set. No target above 218 is claimed in this table.

All 19 new searches used **no omission theorem**. The no-quarter solver at 218 is likewise included. Earlier cases 150–178 used the proved quarter gate; 32–148 used plain exact bitset search. Search source and timing records accompany the work. These are reproducible exhaustive computations, not externally verified certificates or priority claims. The original [paper §15 question (3)](https://arxiv.org/pdf/2612.28414#page=56) reports checks through 100; later work states an eventual formula without an explicit starting threshold. The larger past runs reported in conversation were not substituted for these logs.

## New mathematical restriction

[STABILITY.md](STABILITY.md) gives the exact density inequality and a universal omission lower bound approaching **9/26 ≈ 34.6%** rather than 1/3. For counterexamples with a negligible number of small outsiders, the same argument forces an omission fraction approaching 3/8. The 34.6% is asymptotic, not a finite guarantee at every solved target. Neither 40% nor the all-even threshold is proved. Keep the stronger analytic statement and the finite computation separate. Project direction: Trent (trentmeta); code, proof and internal review are AI-assisted.

## Reproduce

```sh
python3 verify_profile.py
python3 audit_coverage.py | cmp - exact-32-through-218.csv
g++ -O3 -march=native -std=c++17 -Wall -Wextra gap.cpp -o gap
./gap 180 216 1 1900000000 0
```

The last command may take several minutes. The final 0 disables the quarter gate; mode 1 uses the disjoint-pair restricted-sum interval. In a search prefix, the deficit bitset exactly records 2m minus sums of already-selected subsets. Adding x shifts the deficits by x; if x was a current deficit, the candidate is forbidden. Include/exclude branches enumerate all fixed-size completions. For each interval prune a selected r-completion would necessarily contain a distinct j-sum in the certified interval, by fixing its j−2 smallest selected elements and counting disjoint pairs for the residual sum. A previously reachable deficit in that interval makes that branch impossible. The code was audited independently without finding an unsound prune.

To recreate the carried runs, compile `carried/gaps.cpp` (earlier ranges) and the same `gap.cpp` solver for the newer ranges. Earlier command lines are documented in the separate review notes. BUDGET, timeout and a missing row never count as NO. Untimed results do not support a hardware-speed claim.
