<!-- Provenance: based on audit agent7-referee/CORRECTED_PROOF.md
     (source SHA-256 below, before this header), with presentation
     repairs only: the Claim A rounding equivalence made explicit in
     the notation paragraph, and the w=1, p=3, h=5, x=6 split in §6.
     Constants, thresholds, and conclusions unchanged.
     Source SHA-256 (before this header):
     823600bd5b2ff2f5ba7488b7f538b6fdafbb57967412b8555ee25f8c42131ba6
     Status: Claim A PROVEN analytic q>=23 and FORMALLY VERIFIED in
     Lean (../lean/README.md); q>=15 computer-assisted extension separately
     COMPUTATIONALLY VERIFIED (§8). Claims B/C and the sharper 12h>=5q-12 are
     PROVEN modulo Lev/FLP and are not in this file or in Lean; full boundary
     exclusion is separately COMPUTATIONALLY VERIFIED. Not peer-reviewed.
     Originality UNRESOLVED; no novelty/priority/first/strongest claim.
     Credit: Cinna Davis prominent, §4 general only (not cited for any step
     here); Zhuang–Li–Cai–Yang §15 Question 3; Alon (1987); Matijasevick;
     Lev; Freiman–Low–Pitman — see ../ACKNOWLEDGMENTS.md. AI systems assisted
     with proof auditing, computation, and drafting. See ../STATUS.md. -->

# Corrected proof — Erdős #361 interval omission bound (Agent 7 referee)

## Statement and classification

**Theorem (PROVEN, analytic, q ≥ 23).** Let `q = ceil(m/3) ≥ 23`,
`H = [floor(2m/3), m] ∩ Z`. If `A ⊆ {1,…,m}` has no subset summing to `2m`
and `|A| ≥ q+2`, then `h = |H \ A|` satisfies

`5h > 2q − 3`, equivalently `h ≥ ceil((2q−2)/5)`.

In particular the bound holds for `q ≥ 37`.
The proof below is the draft's architecture with every repair made explicit,
including the `r=2, z=0` derivation edge in equation (2) found by Agent 3,
which neither Agent 2's nor Agent 6's corrected proof closed explicitly
(both asserted `|Y(z)| ≥ t+1−a` also when the defining interval is empty,
without the argument in §3 below; the inequality is true, the justification
was missing). The threshold improvement `37 → 23` is Agent 6's (enlarged `B`
in `w=1`, per-index excess bounds in `w=0`, equation (4) at `w=0,p=5,h=8`),
audited line by line by the referee. A computer-assisted extension to
`q ≥ 15` is given separately in §8 and is **not** part of the analytic proof.

Notation: write `m = 3q − r`, `r ∈ {0,1,2}`, `c = m − q = 2q − r`.
Then `c = floor(2m/3)` (check the three residue classes), `H = [c,m]`,
`|H| = q+1`, and `2m = 3c + r`. "Safe" means no subset sums to `2m`.
A "hole" is an index `d ∈ [0,q]` with `m−d ∉ A`; there are `h` holes.
`ΣV` denotes subset sums of `V`, including `0`.
The equivalence `5h > 2q−3 ⟺ h ≥ ceil((2q−2)/5)` is integer arithmetic:
`5h > 2q−3 ⟺ 5h ≥ 2q−2 ⟺ h ≥ ceil((2q−2)/5)`.

The bound is conditional on `|A| ≥ q+2`. It is sharp in that hypothesis:
`A = H` is safe (two elements sum to at most `2m−1`; the three smallest sum
to `3c+3 = 2m−r+3 > 2m`), has `|A| = q+1` and `h = 0`.

## 1. Lemma 1 (central interval)

For any positive integer `u`, a safe set contains at most `u+1` members in
`[c−u+1, c+u]`.

*Proof.* Subtracting `c`, it suffices to show a subset `S ⊆ [1−u,u]` with no
three distinct elements summing to `r` has `|S| ≤ u+1`, since three such
elements would give three elements of `A` summing to `3c+r = 2m`.
Reflection `x ↦ 1−x` preserves `[1−u,u]` and sends a triple sum `s` to
`3−s`, exchanging `r=1` and `r=2`; assume `r ∈ {0,1}`.
If `r=0` and `0 ∈ S`, at most one of each pair `±j` (`1≤j≤u−1`) occurs,
plus `0` and possibly `u`: at most `u+1`.
Otherwise let `P` be the positive elements of `S`; let `N` be the absolute
values of the negative elements if `r=0` (so `0 ∉ S`), and
`N = {1−x : x ∈ S, x ≤ 0}` if `r=1`. Then `P ⊆ [1,u]`,
`N ⊆ [1,u−1+r]`, `|S| = |P|+|N|`. All-positive triples sum to more than
`r` and all-nonpositive triples to less than `r`, so the forbidden triples
are exactly the mixed ones: a sum of two distinct elements of `P` is not
in `N`, and a sum of two distinct elements of `N` minus `r` is not in `P`.
If either side is empty, `|S| ≤ u`. Else put `α = min P`, `β = min N`.
If `β > α`, translating `P∖{α}` by `+α` gives a set disjoint from `N`,
both inside `[α+1,∞)`, with at most `α+1−r` translated values exceeding
`u−1+r` (since `p+α > u−1+r`, `p ≤ u` forces `p ≥ u+r−α`, giving
`α+1−r` possible values); counting in `[α+1,u−1+r]` gives
`|N|+|P|−1−(α+1−r) ≤ u−1+r−α`, hence `|P|+|N| ≤ u+1`.
If `β ≤ α`, translating `N∖{β}` by `+(β−r)` gives a set disjoint from
`P`, inside `[β,∞)`, losing at most `β−1` values above `u` (since
`n+β−r > u`, `n ≤ u−1+r` forces `n ≥ u−β+r+1`, giving `β−1` possible
values); counting in `[β,u]` gives `|P|+|N|−1−(β−1) ≤ u−β+1`, hence
`|P|+|N| ≤ u+1`. ∎

## 2. Lemma 2 / equation (1)

Let `E = A ∩ [1,c−1]`. If `z ∈ [0,2q]` is a subset sum of `E`, then
`h ≥ ceil(min(z,2q−z)/2)`; consequently

`z ≤ 2h` or `z ≥ 2q−2h`.   (1)

*Proof.* For distinct `d,e ∈ [0,q]` with `d+e = z`, at least one of
`m−d, m−e` is omitted from `A`, else those two elements together with an
`E`-subset summing to `z` (disjoint from `H`, since `E ∩ H = ∅`) sum to
`2m`. These pairs are pairwise disjoint. Their number is
`ceil(min(z,2q−z)/2)`: for `z ≤ q` the pairs are
`{0,z},{1,z−1},…` with the middle point excluded when `z` is even, giving
`ceil(z/2)`; for `z ≥ q` symmetrically `ceil((2q−z)/2)`.
Hence the bound. If `2h < z < 2q−2h` then `min(z,2q−z) > 2h`, so its
half-ceiling exceeds `h`, contradiction; this gives (1). ∎

## 3. Setup and equation (2), including the r=2, z=0 edge

Assume `q ≥ 15` (the analytic theorem will use `q ≥ 23`; §8 uses `q ≥ 15`),
`A` safe, `|A| ≥ q+2`, and for contradiction `5h ≤ 2q−3`.
Then `2h ≤ (4q−6)/5 ≤ q−2 < q` (using `q ≥ 4`), `3h < 2q−2h`, and
`X := A ∩ [1,q] ⊆ E` (since `q ≤ c−1 = 2q−r−1` for `q ≥ 3`).
Put `a = |X|`. Also `q ≤ 3h+1` will be proved in §4; first equation (2).

**Equation (2).** For `z ∈ ΣX` with `z ≤ q`,

`ceil(z/2) + 1 − a ≤ |Y(z)| ≤ max(0, z + 4h − 2q + 3)`,   (2)

where `Y(z) = A ∩ [q+1, q−r+z+1]` (possibly empty).

*Proof.* By (1), `z ≤ 2h` or `z ≥ 2q−2h`; the second is impossible since
`2q−2h > q ≥ z`. Hence `z ≤ 2h ≤ q−2`.
Let `t` count holes in `[0,z]`. Lemma 2's pairs for `z` lie inside `[0,z]`
(as `z ≤ q`), so `t ≥ ceil(z/2)`.
Apply Lemma 1 with `u = q−z−1 ≥ 1`. The central interval is
`[c−u+1, c+u] = [q−r+z+2, m−z−1]`. Above it lie exactly the chosen points
`m−d` for `d ≤ z`, numbering `z+1−t`. Inside it lie at most `q−z` chosen
points. Since `|A| ≥ q+2`, at least
`(q+2) − (z+1−t) − (q−z) = t+1` chosen points are `≤ q−r+z+1`
(which is `< c`, since `z ≤ q−2`).

Lower bound for `|Y(z)|`, with the edge case made explicit:
- If `q−r+z+1 > q`, those `t+1` points split into points in `[1,q]`
  (at most `a` of them) and points in `Y(z)`, so `|Y(z)| ≥ t+1−a`.
- If `q−r+z+1 ≤ q` (this happens exactly for `(r,z) ∈ {(1,0),(2,0),(2,1)}`;
  the genuine derivation edge is `r=2, z=0`, endpoint `q−1`), then
  `Y(z) = ∅` and the `t+1` points all lie in `[1,q]`, i.e. in `X`, so
  `t+1 ≤ a`. Hence `ceil(z/2)+1−a ≤ t+1−a ≤ 0 = |Y(z)|`.

In both cases `|Y(z)| ≥ ceil(z/2)+1−a` (using `t ≥ ceil(z/2)` in the
first case). This explicit split is the repair Agent 3 identified;
without it the splitting step is unjustified when the endpoint is `≤ q`.

Upper bound: if `Y(z)` is empty there is nothing to show. Else each
`y ∈ Y(z)` lies in `E` (its value is `≤ q−r+z+1 ≤ c−1` since `z ≤ q−2`),
satisfies `q < y ≤ q−r+z+1 ≤ 2q`, so by (1) and `y > q > 2h`,
`y ≥ 2q−2h`. Pairs of distinct indices in `[z+1,q]` summing to `y`:
since `y ≤ q+z+1`, the smaller index ranges over
`[z+1, floor((y−1)/2)]`, so their number is
`max(0, ceil((y−2z−2)/2))`. Each such pair needs a hole in `[z+1,q]`
(by the Lemma 2 argument applied to the subset sum `y` of `E`), and only
`h−t` holes lie there. Thus `y ≤ 2z+2+2(h−t) ≤ z+2h+2` (using
`t ≥ z/2`). Hence every `y ∈ Y(z)` lies in `[2q−2h, z+2h+2]`, an
interval of `z+4h−2q+3` integers, giving the right side of (2). ∎

Note the right side of (2) vanishes for `z ≤ h`, since then
`z+4h−2q+3 ≤ 5h−2q+3 ≤ 0`.

**Equation (3).** If `z ∈ ΣX`, `z ≤ q`, and `z > 2a−2`, then

`z ≥ 4q−8h−4−2a ≥ 2h+2−2a`.   (3)

*Proof.* The left side of (2) is at least `1`, so the right side is not
the `max` with `0`, and `z+4h−2q+3 ≥ ceil(z/2)+1−a ≥ z/2+1−a`, giving
the first inequality. The second is `4q−10h−6 = 2(2q−5h−3) ≥ 0`. ∎

## 4. Forcing h large; splitting X

If `q > 3h+1`, every `x ∈ X` satisfies `x ≤ 2h` by (1) (the alternative
`x ≥ 2q−2h > q` is impossible). Partial sums of `X` cannot first exceed
`2h`: the first such partial sum would be at most `4h < 2q−2h` and at
most `2q`, violating (1). So the total `z_X` of `X` is at most `2h ≤ q`,
and at least `a(a+1)/2`, whence `ceil(z_X/2) ≥ a` (direct for `a ≤ 2`;
for `a ≥ 3`, `a(a+1)/4 ≥ a`). Then (2) at `z_X` forces
`1 ≤ max(0, z_X+4h−2q+3) ≤ max(0, 6h−2q+3)`, so `6h−2q+3 ≥ 1`,
contradicting `q > 3h+1`. Hence

`q ≤ 3h+1`, i.e. `h ≥ (q−1)/3`.

For `q ≥ 23`, `h ≥ 8`; for `q ≥ 15`, `h ≥ 5`.

Split `X` into `p` small entries `≤ h` and `w = a−p` large entries in
`(h,q]`. Put `T = p(p+1)/2`. Since `3h < 2q−2h`, adding small entries one
at a time to a partial sum `≤ 2h` gives a sum `≤ 3h < 2q−2h`, which by
(1) cannot exceed `2h`; so every subset sum of the small entries is
`≤ 2h`. Each large entry is itself `≤ 2h` by (1), and the same no-jump
argument starting from a large entry shows **a large entry plus any
subset of the small entries is `≤ 2h`**. (The draft gestures at this;
it is load-bearing in both `w ≥ 2` and `w = 1` and is stated here
explicitly.)
The small entries have at least `T+1` subset sums: adjoining the `i`-th
smallest small entry `x_i` adds at least `i` new sums above the previous
total `S_{i−1}`, namely `S_i` and `S_i − x_j` for `j < i`, all
`> S_{i−1}` since `x_i > x_j`.

## 5. Equation (4)

Let `s` be the greatest element of `ΣX` with `s ≤ q` (exists, `0 ∈ ΣX`);
then `s ≤ 2h` by §3. Put `Y = Y(s)`. Every `y ∈ Y` satisfies
`2q−2h ≤ y ≤ s+2h+2 ≤ 4h+2`, and `Y ⊆ E`.

**Equation (4).** For nonempty `B ⊆ ΣX ∩ [4h−q, 2h]` and `|Y| ≥ 2`,

`h ≥ 2|Y| + |B| − 4`.   (4)

*Proof.* Each element of `(2∧Y) + B` (sums of two distinct elements of
`Y` plus an element of `B`) is a subset sum of `E`: the `X`-part giving
the `B`-summand is disjoint from the two `Y`-elements since `X ≤ q < Y`.
It lies between `2(2q−2h) + (4h−q) = 3q` and
`(4h+2) + (4h+1) + 2h = 10h+3 ≤ 4q−3` (two distinct `Y`-elements, so the
second is at most `4h+1`; and `5h ≤ 2q−3`). Since `m = 3q−r ≤ 3q` and
`m+q = 4q−r ≥ 4q−2`, these sums lie in `[m, m+q]`. Their complements to
`2m` are distinct elements of `[m−q, m] = H` that must be omitted from
`A` (else together with the disjoint `E`-subset they sum to `2m`).
Hence `h ≥ |(2∧Y) + B|`.
Now `|2∧Y| ≥ 2|Y|−3`: with `Y` sorted, the sums of the least element
with each other element (`|Y|−1` sums, all `≤` least+largest) and of the
largest with each interior element (`|Y|−2` sums, all `>` least+largest)
are distinct. And nonempty finite integer sets `U, B` satisfy
`|U+B| ≥ |U|+|B|−1` by the increasing chain
`u_1+b_1 < u_2+b_1 < … < u_i+b_1 < u_i+b_2 < … < u_i+b_j`.
Combining gives (4). ∎

## 6. Cases w ≥ 2 and w = 1 (need only h ≥ 5)

**Case `w ≥ 2`.** Any two large entries sum to more than `2h` and at most
`2q`, so by (1) at least `2q−2h`. Writing them `l_1 < … < l_w`, for
`i ≥ 2`, `2l_i > l_1 + l_i ≥ 2q−2h`, so **`l_i ≥ q−h+1`** (strict; the
draft stated only `≥ q−h`, which is one too weak for the bound on `s`
below — this is the draft's off-by-one, repaired here).
Let `B = {l_i + t : 2 ≤ i ≤ w, t ∈ Σ(small)}`. By §4,
`B ⊆ [q−h+1, 2h] ⊆ ΣX ∩ [4h−q, 2h]` (using `2q ≥ 5h`), nonempty, and
by the sumset bound `|B| ≥ (w−1) + (T+1) − 1 = w+T−1`.
Since `B ⊆ ΣX` with elements `≤ 2h < q`,
`s ≥ max B ≥ min B + |B| − 1 ≥ q−h+w+T−1`.
With `s ≤ 2h` and `T ≥ p`, `a = p+w ≤ 3h−q+1`.
By (2), `|Y| ≥ s/2 + 1 − a ≥ (3q−7h)/2 ≥ 7/2` (using `q ≥ (5h+3)/2`
and `h ≥ 5`), so `|Y| ≥ 2` and (4) applies:
`h ≥ 2|Y| + |B| − 4 ≥ s + 2 − 2a + w + T − 1 − 4 ≥ q − h + 2T − 2p − 4
≥ q − h − 4` (since `2T−2p = p(p−1) ≥ 0`).
But `q > 2h+4` (for `h ≥ 6` from `q ≥ (5h+3)/2`; for `h = 5` from
`q ≥ 15 > 14`), so `h > h`, contradiction. ∎

**Case `w = 1`** (Agent 6's enlarged `B`; the draft's `B = {s}` needed
`h > 9`). Let `x` be the large entry and `σ` the small total. Then
`σ ≤ h−1`, since `x ≥ h+1` and `x + σ ≤ 2h` by §4. Applying (2) to
`z = σ ≤ h` (right side vanishes) gives `ceil(σ/2) ≤ p`, so
`T ≤ σ ≤ 2p` and `p ≤ 3`. If `x≤2p`, then `h≥5` and `x>h` force
`p=3`, `h=5`, `x=6`. But then `σ≥T=6`, contradicting `x+σ≤2h=10`.
Thus `x>2p=2a−2` and `x≤q`, so by (3) `x ≥ 2h−2p`. All subset sums of `X` are `≤ 2h < q`, so
`s = x + σ ≥ 2h − 2p + T`.
The `≥ T+1` distinct values `x + t`, `t ∈ Σ(small)`, lie in `[x, 2h]`;
take `B` to be those in the window `[4h−q, 2h]`. Note
`4h−q ≤ (3h−3)/2` (from `q ≥ (5h+3)/2`).
- `p ≤ 2`: `x ≥ 2h−2p ≥ 4h−q` (for `p=2` this uses `h ≥ 5`:
  `2h−4 ≥ (3h−3)/2 ⟺ h ≥ 5`), so all `T+1` values lie in `B`.
- `p = 3`: `x ≥ max(h+1, 2h−6)`, and `4h−q − x ≤ 1` (check:
  `h=5,6,7,8` give `4h−q ≤ 6,7,9,10` against `x ≥ 6,7,8,10`;
  for `h ≥ 9`, `2h−6 ≥ (3h−3)/2`). Since the values `x+t` are distinct
  integers `≥ x`, at most one falls below `4h−q`; hence
  `|B| ≥ (T+1) − 1 = 6`. (This distinct-integer step is the one
  justification Agent 6 compressed; it is needed at `h=7`.)

By (2), `|Y| ≥ ceil(s/2) + 1 − (p+1)`. Table:
- `p=0`: `x = 2h` (by (3) `x ≥ 2h`, and `x ≤ 2h`), `s = 2h`,
  `|Y| ≥ h`, `|B| ≥ 1`, (4) gives `h ≥ 2h−3`.
- `p=1`: `s ≥ 2h−1`, `|Y| ≥ h−1`, `|B| ≥ 2`, (4) gives `h ≥ 2h−4`.
- `p=2`: `s ≥ 2h−1`, `|Y| ≥ h−2`, `|B| ≥ 4`, (4) gives `h ≥ 2h−4`.
- `p=3`: `s ≥ 2h`, `|Y| ≥ h−3 ≥ 2`, `|B| ≥ 6`, (4) gives `h ≥ 2h−4`.

Each contradicts `h ≥ 5`. ∎

## 7. Case w = 0, h ≥ 8

Now `a = p`, `s` is the total of `X`, `s ≤ 2h`, `ceil(s/2) ≥ p`
(since `s ≥ T`). If `p = 0`, (2) at `z = 0` gives
`1 ≤ |Y(0)| ≤ max(0, 4h−2q+3) = 0`, contradiction (the lower bound here
uses the explicit edge-case split in §3 when `r = 2`).
Each entry `x ≤ h`, so (2) at `z = x` (right side vanishes) gives
`ceil(x/2) + 1 − p ≤ 0`, i.e. `x ≤ 2p−2`; for `p = 1` this contradicts
`x ≥ 1`, so `p ≥ 2` (the draft continued past this false bound at
`p=1`; repaired here by disposing of `p=1` immediately).
By (3), no subset sum lies in `(2p−2, 2h+2−2p)`: any subset sum
`z ≤ s ≤ 2h < q` with `z > 2p−2` satisfies `z ≥ 2h+2−2p`.
Since `0` is a subset sum and `s > 2p−2` (else `ceil(s/2) ≤ p−1`),
consecutive subset sums around that interval differ by at least
**`2h+4−4p`** (the required gap; the draft asserted this without the
derivation).

*Gap lemma.* For entries `x_1 < … < x_p` with prefix sums
`S_i = x_1+…+x_i`, `S_0 = 0`, every gap between consecutive subset sums
is at most `G := max_i (x_i − S_{i−1})`.
*Proof.* The intervals `[v, v+G]` over subset sums `v` of the first `i`
entries cover `[0, S_i+G]`, by induction: true for `i=0`; the step
covers `[0, S_{i−1}+G]` and `[x_i, S_i+G]`, which overlap or touch since
`x_i ≤ S_{i−1}+G` by definition of `G`. If consecutive subset sums
`u < v` had `v − u > G`, choose `ε` with `0 < ε < v−u−G`; the point
`u+G+ε` is covered by some `[t, t+G]` with `t` a subset sum, giving
`u < t < v`, contradiction. ∎
(The draft's span-overlap sentence does not prove this; the covering
argument above does.)

Write excesses `e_i = x_i − i ≥ 0`. They are nondecreasing
(`x_{i+1} ≥ x_i+1`) and `Σe_i = s − T ≤ 2h − T`. Hence
`(p−i+1)e_i ≤ 2h−T` (per-index bound, Agent 6) and, since
`S_{i−1} ≥ i(i−1)/2`,
`x_i − S_{i−1} ≤ i + e_i − i(i−1)/2`.

- `p ≥ 7`: using `e_i ≤ 2h−T` and `i − i(i−1)/2 ≤ 1`,
  gap `≤ 1 + 2h − T < 2h+4−4p` since `T = p(p+1)/2 > 4p−3`.
  Contradiction.
- `p = 6`: `T = 21 ≤ 2h` forces `h ≥ 11`. Gap `≤ 1+2h−21 = 2h−20`,
  equal to the required gap. Equality would need some `i ∈ {1,2}`
  (where `i − i(i−1)/2 = 1`) with `e_i = 2h−T =: E ≥ 1`
  (since `2h ≥ 22`) and `S_{i−1} = i(i−1)/2`; but then
  `Σe_j ≥ (7−i)E ≥ 5E > E ≥ Σe_j`, impossible. So gap `<` required.
  Contradiction.
- `p = 5, h ≥ 9`: the differences are at most
  `1+(2h−15)/5`, `1+(2h−15)/4`, `(2h−15)/3`, `(2h−15)/2 − 2`, `2h−20`,
  each `< 2h−16` (required gap) for `h ≥ 9` by direct algebra
  (tightest: `1+(2h−15)/4 < 2h−16 ⟺ 53 < 6h`). Contradiction.
- `p = 5, h = 8`: excess sum `s−15 ≤ 1`, so `X = {1,2,3,4,5}` (`s=15`)
  or `X = {1,2,3,4,6}` (`s=16`); in both cases subset sums are all of
  `[0,s]`. Here `q ∈ [22,25]` (from `40 ≤ 2q−3` and `q ≤ 25`),
  `|Y| ≥ ceil(s/2)+1−5 = 4`, and `B = ΣX ∩ [32−q, 16]` has `|B| ≥ 6`
  (worst case `s=15, q=22`: `B = [10,15]`). Equation (4) gives
  `h ≥ 2·4 + 6 − 4 = 10 > 8`. Contradiction.
- `p = 4, h ≥ 8`: differences at most `1+(2h−10)/4`, `1+(2h−10)/3`,
  `h−5`, and for `i=4`, `x_4 − S_3 ≤ 6−6 = 0` (entry cap `x_4 ≤ 6`,
  `S_3 ≥ 6`); each `< 2h−12` for `h ≥ 8`. Contradiction.
- `p = 3`: differences `≤ 4, 3, 1` by the entry cap `4`; gap `≤ 4 <
  2h−8` for `h ≥ 8`. Contradiction.
- `p = 2`: gap `≤ 2 < 2h−4` for `h ≥ 8`. Contradiction.

Thus `w = 0` is impossible for `h ≥ 8`. Combined with §6 (`h ≥ 5`
suffices there) and `h ≥ ceil((q−1)/3) ≥ 8` for `q ≥ 23`, all cases contradict
`5h ≤ 2q−3`. Hence `5h > 2q−3` for `q ≥ 23`, and in particular for
`q ≥ 37`. ∎ **PROVEN (analytic).**

Remark on thresholds. The draft's own arithmetic (without Agent 6's
improvements) already closes at `q ≥ 30` when integer `h` is used
exactly (Agent 3's constants scan; e.g. `w=0,p≤5` needs
`4q−8h−4−2p > 16`, worst case `q=30,h=11,p=5` gives `18 > 16`, while
`q=29,h=11` gives `14`). Agent 2's `q ≥ 32` for that subcase came from
the cruder estimate `4q−8h ≥ (4q+24)/5`. The stated `q ≥ 37` was never
sharp; `q ≥ 23` analytic and `q ≥ 15` computer-assisted (§8) supersede it.

## 8. Computer-assisted extension to q ≥ 15 (separate; COMPUTATIONALLY VERIFIED)

This section is not analytic proof. Classification:
**COMPUTATIONALLY VERIFIED** extension, on top of the PROVEN analytic
reduction.

For `q ≥ 15`, §4 gives `h ≥ 5`; §6 rules out `w ≥ 2` and `w = 1`;
§7 rules out `w = 0` with `h ≥ 8`. Remaining: `w = 0`, `h ∈ {5,6,7}`,
with `5h ≤ 2q−3`, `q ≤ 3h+1`, `q ≥ 15`: exactly nine pairs
`(h,q) ∈ {(5,15),(5,16),(6,17),(6,18),(6,19),(7,19),(7,20),(7,21),(7,22)}`.

Necessary conditions on `X` in this subcase, all proved analytically
above: `p ≥ 1` (`p=0` ruled out by (2) at `z=0`); every entry
`≤ min(h, 2p−2)` (definition of `w=0` plus (2) at singletons); total
`s ≤ 2h` (§4); every subset sum `z > 2p−2` satisfies the strong form of
(3), `z ≥ 4q−8h−4−2p` (applicable since `z ≤ s ≤ 2h < q`).
Exhaustive enumeration of all `X` satisfying these conditions finds
**no survivors** for any of the nine pairs. Since the conditions are
necessary, `w = 0` is impossible there, completing `q ≥ 15`.

Checker code and outputs for this extension are not in this
repository; the extension is **COMPUTATIONALLY VERIFIED** as reported,
pending in-repo archiving. Boundary contrast: at `q=14, h=5`,
`X = {1,2,3,4}` survives these necessary conditions, so this method
cannot go below `q=15` without more structure. That is a statement about
the method, not a counterexample. Combined with the exact finite search
`5 ≤ q ≤ 14` (README/STATUS label tables), the bound holds for all
`q ≥ 5`: analytic `q ≥ 23`, computer-assisted `15 ≤ q ≤ 22`, exact
finite search `5 ≤ q ≤ 14`, and REFUTED at `q=4`.
