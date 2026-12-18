# Erdős #361: the even half-cutoff question

## Update: exact checks through 218 and a 9/26 omission bound

Verified all 94 even targets from 32 through 218. Separately, we prove that any sequence of counterexamples with targets growing without bound would have to omit at least a 9/26 fraction (about 34.6%) of the standard interval in the limit. This does not settle the conjecture.

- [Read the 9/26 proof](stability/STABILITY.md)
- [See all 94 results](stability/exact-32-through-218.csv)
- [Reproduce the results](stability/README.md)

## Earlier result: the finite quarter bound

**Any counterexample in the even half-cutoff problem must omit at least a quarter of the standard interval.**

For even n=2m≥32, put H={floor(2m/3),…,m}. If A is a subset of {1,…,m}, no subset of A sums to 2m, and A is larger than H, then

    |H ∖ A| ≥ ceil(|H|/4).

[Read the proof](QUARTER.md). Its two disjoint pair matchings force separate holes. At the boundary where they can share a single position, the count is still enough to get a contradiction. The exact inequality in the proof is 4|H ∖ A|>|H|−1, which is equivalent to the displayed bound because the quantities are integers.

This excludes counterexamples close to the interval, not all counterexamples. It does **not** settle [the all-even n≥32 question](https://arxiv.org/pdf/2612.28414#page=56), establish a 40% bound, or claim priority. [Davis's eventual formula and restricted-sum argument](https://github.com/1337isnot1337/solved-conjectures/blob/d169ea9/results/erdos-361-critical/PROOF.md) are important prior work; the numerical threshold is a separate question.

Run the supporting arithmetic check:

```sh
python3 quarter_checks.py
```

This check is not the proof. The mathematical argument is in the note. Project direction: Trent ([@trentmeta](https://github.com/trentmeta)). Proof development and checks were AI-assisted; this note has not been peer-reviewed.

Suggested citation: Trent (trentmeta), “A quarter-omission bound for the Erdős 361 half cutoff,” research note, December 2026. Cite the commit or revision you checked.
