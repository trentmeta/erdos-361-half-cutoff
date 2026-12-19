import Core

/-!
# Erdős #361 — Lean §4 infrastructure and equation (4) (Agent 11, swarm 2026-12-18)

Attribution: this project is a respectful continuation of existing Erdős #361
research. Cinna Davis's eventual exact formula and Section 4 restricted-sum
argument, Zhuang–Li–Cai–Yang §15 Question 3 (p. 56), Alon (1987), and
Matijasevick are prior work to be credited prominently in any public write-up;
exact applicability of Davis §4 to the restricted-sum step formalized here was
not re-verified in this pass and must be checked before citing it for that
step. Nothing here claims novelty, priority, or a strongest known result, and
nothing implies collaboration or endorsement. AI assistance is disclosed:
this file was produced with AI assistance and checked by the Lean kernel
(build log alongside).

STATUS: this file formalizes, on top of Agent 5's `Core.lean` (Lemma 1,
equations (1)–(3)), the §4 subset-sum infrastructure of the corrected
q ≥ 23 proof (no-jump bounds, `q ≤ 3h+1`, at least `T+1` subset sums of the
small entries) and equation (4) (restricted-sum bound `|2∧Y| ≥ 2|Y|-3`,
sumset bound `|U+B| ≥ |U|+|B|-1`, complement injection into the holes),
plus the element bounds for `Y(z)` used to apply (4) with `Y = Y(s)`.
It does NOT prove the main omission-bound theorem: the `w≥2`/`w=1`/`w=0`
cases, the choice of `s` as greatest subset sum `≤ q`, and final assembly
remain UNRESOLVED. No `sorry`/`admit`/custom axioms in proved material;
see `#print axioms` at the end. Lean 4 core only (no Mathlib), nodup lists
for finite-set cardinality, as in `Core.lean`.

Endpoint conventions (faithfulness): all bounds that would involve Nat
truncation are stated additively, e.g. `2*q ≤ 2*h + y` for `y ≥ 2q-2h`
and `4*h ≤ q + b` for `b ≥ 4h-q`; conclusions avoid truncated subtraction
(`2*|Y| + |B| ≤ h + 4` for `h ≥ 2|Y| + |B| - 4`).
-/

namespace Erdos361Eq4

open Erdos361Core

/-! ## Generic Nat-list helpers -/

/-- A nonempty list of naturals has a least element (in the list). -/
theorem exists_min_mem_nat {l : List Nat} (hl : l ≠ []) :
    ∃ α ∈ l, ∀ x ∈ l, α ≤ x := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    by_cases ht : t = []
    · exact ⟨a, by simp, by intro x hx; simp [ht] at hx; omega⟩
    · obtain ⟨β, hβ, hmin⟩ := ih ht
      by_cases hab : a ≤ β
      · exact ⟨a, by simp, by
          intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · omega
          · have := hmin x hx; omega⟩
      · exact ⟨β, by simp [hβ], by
          intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · omega
          · exact hmin x hx⟩

/-- A nonempty list of naturals has a greatest element (in the list). -/
theorem exists_max_mem_nat {l : List Nat} (hl : l ≠ []) :
    ∃ α ∈ l, ∀ x ∈ l, x ≤ α := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    by_cases ht : t = []
    · exact ⟨a, by simp, by intro x hx; simp [ht] at hx; omega⟩
    · obtain ⟨β, hβ, hmax⟩ := ih ht
      by_cases hab : β ≤ a
      · exact ⟨a, by simp, by
          intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · omega
          · have := hmax x hx; omega⟩
      · exact ⟨β, by simp [hβ], by
          intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · omega
          · exact hmax x hx⟩

/-- Membership in an erased list (nodup essential: `erase` removes only
the first occurrence, so without nodup `b ∈ [b,b].erase b`). -/
theorem mem_erase_iff {a b : Nat} {l : List Nat} (hl : l.Nodup) :
    a ∈ l.erase b ↔ a ≠ b ∧ a ∈ l := by
  induction l with
  | nil => simp
  | cons x t ih =>
    have hnodup := List.nodup_cons.mp hl
    by_cases hxb : x = b
    · subst hxb
      rw [List.erase_cons_head]
      constructor
      · intro h
        exact ⟨fun hab => hnodup.1 (hab ▸ h), by simp [h]⟩
      · intro h
        simp only [List.mem_cons] at h
        rcases h.2 with h2 | h2
        · exact absurd h2 h.1
        · exact h2
    · have herase : (x :: t).erase b = x :: t.erase b := by
        rw [List.erase_cons]
        simp [hxb]
      rw [herase]
      simp only [List.mem_cons]
      constructor
      · intro h
        rcases h with rfl | h
        · exact ⟨hxb, Or.inl rfl⟩
        · have h2 := (ih hnodup.2).mp h
          exact ⟨h2.1, Or.inr h2.2⟩
      · intro h
        rcases h.2 with rfl | h2
        · exact Or.inl rfl
        · exact Or.inr ((ih hnodup.2).mpr ⟨h.1, h2⟩)

/-- Erasing preserves nodup. -/
theorem nodup_erase {l : List Nat} (hl : l.Nodup) (a : Nat) :
    (l.erase a).Nodup := by
  induction l with
  | nil => simp
  | cons x t ih =>
    have hnodup := List.nodup_cons.mp hl
    by_cases hxa : x = a
    · subst hxa
      rw [List.erase_cons_head]
      exact hnodup.2
    · have herase : (x :: t).erase a = x :: t.erase a := by
        rw [List.erase_cons]
        simp [hxa]
      rw [herase, List.nodup_cons]
      refine ⟨?_, ih hnodup.2⟩
      intro hmem
      exact hnodup.1 ((mem_erase_iff hnodup.2).mp hmem).2

/-- Sum of an erased list plus the erased element. -/
theorem sum_erase_add_of_mem {a : Nat} {l : List Nat} (ha : a ∈ l) :
    (l.erase a).sum + a = l.sum := by
  induction l with
  | nil => simp at ha
  | cons x t ih =>
    by_cases hxa : x = a
    · subst hxa
      rw [List.erase_cons_head]
      simp only [List.sum_cons]
      omega
    · have herase : (x :: t).erase a = x :: t.erase a := by
        rw [List.erase_cons]
        simp [hxa]
      have hat : a ∈ t := by
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact absurd rfl hxa
        · exact ha
      rw [herase]
      simp only [List.sum_cons]
      have := ih hat
      omega

/-- An element is at most the sum. -/
theorem mem_le_sum {a : Nat} {l : List Nat} (ha : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at ha
  | cons x t ih =>
    simp only [List.mem_cons] at ha
    simp only [List.sum_cons]
    rcases ha with rfl | ha
    · omega
    · have := ih ha
      omega

/-- Sum monotonicity for nodup lists under value containment. -/
theorem sum_le_of_nodup_subset {B L : List Nat}
    (hB : B.Nodup) (hL : L.Nodup) (hsub : ∀ x ∈ B, x ∈ L) :
    B.sum ≤ L.sum := by
  induction B generalizing L with
  | nil => simp
  | cons a t ih =>
    have hnodup := List.nodup_cons.mp hB
    have haL : a ∈ L := hsub a (by simp)
    have hsub' : ∀ x ∈ t, x ∈ L.erase a := by
      intro x hx
      rw [mem_erase_iff hL]
      exact ⟨fun h => hnodup.1 (h ▸ hx), hsub x (by simp [hx])⟩
    have hle := ih hnodup.2 (nodup_erase hL a) hsub'
    have hsum := sum_erase_add_of_mem haL
    simp only [List.sum_cons]
    omega

/-- Append sum. -/
theorem sum_append_nat (l1 l2 : List Nat) :
    (l1 ++ l2).sum = l1.sum + l2.sum := by
  induction l1 with
  | nil => simp
  | cons a t ih => simp [List.sum_cons, ih]; omega

/-! ## Subset-sum API -/

theorem subsetSum_zero (E : List Nat) : SubsetSum E 0 :=
  ⟨[], by simp, by intro x hx; simp at hx, by simp⟩

theorem subsetSum_singleton_of_mem {E : List Nat} {x : Nat} (hx : x ∈ E) :
    SubsetSum E x :=
  ⟨[x], by simp, by
    intro y hy
    simp only [List.mem_singleton] at hy
    rwa [hy], by simp⟩

theorem subsetSum_mono {E F : List Nat} {z : Nat}
    (hsub : ∀ x ∈ E, x ∈ F) (hz : SubsetSum E z) : SubsetSum F z := by
  obtain ⟨B, hBnodup, hBsub, hBsum⟩ := hz
  exact ⟨B, hBnodup, fun x hx => hsub x (hBsub x hx), hBsum⟩

theorem subsetSum_self {E : List Nat} (hE : E.Nodup) :
    SubsetSum E E.sum :=
  ⟨E, hE, fun _ hx => hx, rfl⟩

/-- A subset sum is at most the total (nodup ambient list). -/
theorem subsetSum_le_sum {E : List Nat} {z : Nat}
    (hE : E.Nodup) (hz : SubsetSum E z) : z ≤ E.sum := by
  obtain ⟨B, hBnodup, hBsub, hBsum⟩ := hz
  rw [← hBsum]
  exact sum_le_of_nodup_subset hBnodup hE hBsub

/-! ## §4 no-jump infrastructure

The dichotomy hypothesis is equation (1) for subset sums of `X`:
every subset sum `z ≤ 2q` satisfies `z ≤ 2h` or `z ≥ 2q-2h`.
Partial sums built one entry at a time cannot land in the forbidden
middle interval, so they stay `≤ 2h`. -/

/-- No-jump, entries bounded by `e`: any nodup sublist of `X` with entries
`≤ e` sums to `≤ 2h`, provided `4h + e < 2q` (so a partial sum `≤ 2h`
plus one more entry is still `< 2q-2h`). Corrected proof §4 uses
`e = h` (small entries, `5h < 2q`) and `e = 2h` (all of `X` when
`q > 3h+1`, giving `6h < 2q`). -/
theorem no_jump_subset_sum_le {X B : List Nat} {e h q : Nat}
    (hdich : ∀ z, SubsetSum X z → z ≤ 2 * q → z ≤ 2 * h ∨ 2 * q - 2 * h ≤ z)
    (hgap : 4 * h + e < 2 * q)
    (hBnodup : B.Nodup) (hBsub : ∀ x ∈ B, x ∈ X)
    (hBe : ∀ x ∈ B, x ≤ e) :
    B.sum ≤ 2 * h := by
  induction B with
  | nil => simp
  | cons x t ih =>
    have hnodup := List.nodup_cons.mp hBnodup
    have ht : t.sum ≤ 2 * h :=
      ih hnodup.2 (fun y hy => hBsub y (by simp [hy]))
        (fun y hy => hBe y (by simp [hy]))
    have hx : x ≤ e := hBe x (by simp)
    have hsum : SubsetSum X (x + t.sum) :=
      ⟨x :: t, hBnodup, hBsub, by simp [List.sum_cons]⟩
    rcases hdich (x + t.sum) hsum (by omega) with h1 | h1
    · simp only [List.sum_cons]; omega
    · omega

/-- No-jump with a large starting entry (corrected proof §4, load-bearing
in `w ≥ 2` and `w = 1`): a large entry `l ≤ 2h` plus any subset of the
small entries (each `≤ h`, all in `X`, `l` not among them) is `≤ 2h`,
provided `5h < 2q`. -/
theorem no_jump_large_add_le {X B : List Nat} {l h q : Nat}
    (hdich : ∀ z, SubsetSum X z → z ≤ 2 * q → z ≤ 2 * h ∨ 2 * q - 2 * h ≤ z)
    (hgap : 5 * h < 2 * q)
    (hlX : l ∈ X) (hl : l ≤ 2 * h)
    (hBnodup : B.Nodup) (hBsub : ∀ x ∈ B, x ∈ X)
    (hBl : l ∉ B) (hBe : ∀ x ∈ B, x ≤ h) :
    l + B.sum ≤ 2 * h := by
  induction B with
  | nil => simp; omega
  | cons x t ih =>
    have hnodup := List.nodup_cons.mp hBnodup
    have hlt : l ∉ t := fun h => hBl (by simp [h])
    have ht : l + t.sum ≤ 2 * h :=
      ih hnodup.2 (fun y hy => hBsub y (by simp [hy])) hlt
        (fun y hy => hBe y (by simp [hy]))
    have hx : x ≤ h := hBe x (by simp)
    have hsum : SubsetSum X (l + (x + t.sum)) := by
      refine ⟨l :: x :: t, ?_, ?_, by simp [List.sum_cons]⟩
      · rw [List.nodup_cons, List.nodup_cons]
        exact ⟨hBl, hnodup.1, hnodup.2⟩
      · intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | rfl | hy
        · exact hlX
        · exact hBsub y (by simp)
        · exact hBsub y (by simp [hy])
    rcases hdich (l + (x + t.sum)) hsum (by omega) with h1 | h1
    · simp only [List.sum_cons]; omega
    · omega

/-! ## Triangular lower bounds (distinct positive entries) -/

/-- Sum of `n` distinct positive integers is at least `n(n+1)/2`
(doubled form to avoid division). Max-removal induction: the maximum is
at least `n`, the rest contribute `(n-1)n/2`. -/
theorem sum_ge_triangular : ∀ (n : Nat) (L : List Nat),
    L.length = n → L.Nodup → (∀ x ∈ L, 1 ≤ x) →
    n * (n + 1) ≤ 2 * L.sum
  | 0, L, hlen, _, _ => by
      have hL : L = [] := List.length_eq_zero.mp hlen
      simp [hL]
  | n + 1, L, hlen, hnodup, hpos => by
      have hLne : L ≠ [] := by
        intro h
        rw [h] at hlen
        simp at hlen
      obtain ⟨M, hM, hmax⟩ := exists_max_mem_nat hLne
      -- n+1 distinct positives in [1,M], so M ≥ n+1.
      have hMge : n + 1 ≤ M := by
        have h := length_le_of_nodup_subset
          (l := L.map (fun x => x - 1)) (m := List.range M)
          (nodup_map_of_inj hnodup (by
            intro x hx y hy hxy
            have hx1 := hpos x hx
            have hy1 := hpos y hy
            omega))
          (by
            intro y hy
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            rw [List.mem_range]
            have hx1 := hpos x hx
            have hxM := hmax x hx
            omega)
        simp only [List.length_map, List.length_range] at h
        omega
      have ih := sum_ge_triangular n (L.erase M)
        (by rw [List.length_erase_of_mem hM]; omega)
        (nodup_erase hnodup M)
        (fun x hx => hpos x ((mem_erase_iff hnodup).mp hx).2)
      have hsum := sum_erase_add_of_mem hM
      have hid : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      omega

/-- At least `T+1` distinct subset sums, `T = p(p+1)/2` (doubled form),
for `p` distinct positive entries (corrected proof §4, small entries).
Max-removal induction: subset sums of the rest are `≤` their total `S'`;
the `p` new sums `total` and `total - x` (`x` in the rest) exceed `S'`
since the removed maximum exceeds each `x`. This is the sorted-adjoining
argument of §4 with the largest entry adjoined last. -/
theorem subset_sums_count : ∀ (n : Nat) (L : List Nat),
    L.length = n → L.Nodup → (∀ x ∈ L, 1 ≤ x) →
    ∃ S : List Nat, S.Nodup ∧ n * (n + 1) + 2 ≤ 2 * S.length ∧
      ∀ z ∈ S, SubsetSum L z
  | 0, L, hlen, _, _ => by
      have hL : L = [] := List.length_eq_zero.mp hlen
      exact ⟨[0], by simp, by simp, by
        intro z hz
        simp only [List.mem_singleton] at hz
        rw [hz]
        exact subsetSum_zero L⟩
  | n + 1, L, hlen, hnodup, hpos => by
      have hLne : L ≠ [] := by
        intro h
        rw [h] at hlen
        simp at hlen
      obtain ⟨M, hM, hmax⟩ := exists_max_mem_nat hLne
      obtain ⟨S', hS'nodup, hS'len, hS'sum⟩ := subset_sums_count n (L.erase M)
        (by rw [List.length_erase_of_mem hM]; omega)
        (nodup_erase hnodup M)
        (fun x hx => hpos x ((mem_erase_iff hnodup).mp hx).2)
      -- New sums: total, and total - x for x in the rest.
      obtain ⟨N, hN⟩ : ∃ N, N = L.sum :: (L.erase M).map (fun x => L.sum - x) :=
        ⟨_, rfl⟩
      have hNlen : N.length = n + 1 := by
        rw [hN]
        simp only [List.length_cons, List.length_map,
          List.length_erase_of_mem hM]
        omega
      have hNgt : ∀ v ∈ N, (L.erase M).sum < v := by
        intro v hv
        rw [hN] at hv
        simp only [List.mem_cons, List.mem_map] at hv
        have hsum := sum_erase_add_of_mem hM
        have hM1 : 1 ≤ M := hpos M hM
        rcases hv with rfl | ⟨x, hx, rfl⟩
        · omega
        · have hxL : x ∈ L := ((mem_erase_iff hnodup).mp hx).2
          have hxM : x ≠ M := ((mem_erase_iff hnodup).mp hx).1
          have hxle : x ≤ M := hmax x hxL
          have hxsum : x ≤ L.sum := mem_le_sum hxL
          omega
      have hNnodup : N.Nodup := by
        rw [hN, List.nodup_cons]
        constructor
        · intro hmem
          rw [List.mem_map] at hmem
          obtain ⟨x, hx, hxeq⟩ := hmem
          have hxL : x ∈ L := ((mem_erase_iff hnodup).mp hx).2
          have hx1 : 1 ≤ x := hpos x hxL
          have hxsum : x ≤ L.sum := mem_le_sum hxL
          omega
        · apply nodup_map_of_inj (nodup_erase hnodup M)
          intro x hx y hy hxy
          have hxL : x ∈ L := ((mem_erase_iff hnodup).mp hx).2
          have hyL : y ∈ L := ((mem_erase_iff hnodup).mp hy).2
          have hxsum : x ≤ L.sum := mem_le_sum hxL
          have hysum : y ≤ L.sum := mem_le_sum hyL
          simp only at hxy
          omega
      refine ⟨S' ++ N, ?_, ?_, ?_⟩
      · refine List.pairwise_append.mpr ⟨hS'nodup, hNnodup, ?_⟩
        intro s hs v hv hcon
        have hsle : s ≤ (L.erase M).sum :=
          subsetSum_le_sum (nodup_erase hnodup M) (hS'sum s hs)
        have hvgt := hNgt v hv
        omega
      · rw [List.length_append, hNlen]
        have hid : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
        omega
      · intro z hz
        rw [List.mem_append] at hz
        rcases hz with hz | hz
        · exact subsetSum_mono (fun x hx => ((mem_erase_iff hnodup).mp hx).2)
            (hS'sum z hz)
        · rw [hN] at hz
          simp only [List.mem_cons, List.mem_map] at hz
          rcases hz with rfl | ⟨x, hx, rfl⟩
          · exact subsetSum_self hnodup
          · have hxL : x ∈ L := ((mem_erase_iff hnodup).mp hx).2
            have hsum := sum_erase_add_of_mem hxL
            have hxsum : x ≤ L.sum := mem_le_sum hxL
            exact ⟨L.erase x, nodup_erase hnodup x,
              fun y hy => ((mem_erase_iff hnodup).mp hy).2, by omega⟩

/-! ## Equation (4) counting ingredients -/

/-- Restricted-sum bound (corrected proof §5): `|2∧Y| ≥ 2|Y|-3` for
`|Y| ≥ 2`, as `2|Y| ≤ |U| + 3` for an explicit nodup list `U` of sums of
two distinct elements. Least/largest argument: `α + y` (`y ≠ α`) are
`≤ α + β`; `β + y` (`y ≠ α, β`) are `> α + β`. -/
theorem restricted_sum_count {Y : List Nat}
    (hYnodup : Y.Nodup) (hYlen : 2 ≤ Y.length) :
    ∃ U : List Nat, U.Nodup ∧ 2 * Y.length ≤ U.length + 3 ∧
      ∀ u ∈ U, ∃ y1 ∈ Y, ∃ y2 ∈ Y, y1 ≠ y2 ∧ u = y1 + y2 := by
  have hYne : Y ≠ [] := by
    intro h
    rw [h] at hYlen
    simp at hYlen
  obtain ⟨α, hα, hαmin⟩ := exists_min_mem_nat hYne
  obtain ⟨β, hβ, hβmax⟩ := exists_max_mem_nat hYne
  have hαβ : α ≠ β := by
    intro h
    have hle := length_le_of_nodup_subset (l := Y) (m := [α]) hYnodup (by
      intro y hy
      have h1 := hαmin y hy
      have h2 := hβmax y hy
      simp only [List.mem_singleton]
      omega)
    simp only [List.length_singleton] at hle
    omega
  obtain ⟨U, hU⟩ : ∃ U, U = (Y.erase α).map (fun y => α + y) ++
      ((Y.erase α).erase β).map (fun y => β + y) := ⟨_, rfl⟩
  have hβerase : β ∈ Y.erase α := (mem_erase_iff hYnodup).mpr ⟨fun h => hαβ h.symm, hβ⟩
  refine ⟨U, ?_, ?_, ?_⟩
  · rw [hU]
    refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
    · apply nodup_map_of_inj (nodup_erase hYnodup α)
      intro x _ y _ hxy
      simp only at hxy
      omega
    · apply nodup_map_of_inj (nodup_erase (nodup_erase hYnodup α) β)
      intro x _ y _ hxy
      simp only at hxy
      omega
    · intro u hu v hv hcon
      rw [List.mem_map] at hu hv
      obtain ⟨y, hy, rfl⟩ := hu
      obtain ⟨y', hy', rfl⟩ := hv
      have hyY : y ∈ Y := ((mem_erase_iff hYnodup).mp hy).2
      have hy'Y : y' ∈ Y := ((mem_erase_iff hYnodup).mp ((mem_erase_iff (nodup_erase hYnodup α)).mp hy').2).2
      have hy'α : y' ≠ α := ((mem_erase_iff hYnodup).mp ((mem_erase_iff (nodup_erase hYnodup α)).mp hy').2).1
      have h1 : y ≤ β := hβmax y hyY
      have h2 : α ≤ y' := hαmin y' hy'Y
      omega
  · rw [hU, List.length_append]
    simp only [List.length_map, List.length_erase_of_mem hα,
      List.length_erase_of_mem hβerase]
    omega
  · intro u hu
    rw [hU, List.mem_append] at hu
    rcases hu with hu | hu
    · rw [List.mem_map] at hu
      obtain ⟨y, hy, rfl⟩ := hu
      exact ⟨α, hα, y, ((mem_erase_iff hYnodup).mp hy).2,
        fun h => ((mem_erase_iff hYnodup).mp hy).1 h.symm, rfl⟩
    · rw [List.mem_map] at hu
      obtain ⟨y, hy, rfl⟩ := hu
      have hyY : y ∈ Y := ((mem_erase_iff hYnodup).mp ((mem_erase_iff (nodup_erase hYnodup α)).mp hy).2).2
      exact ⟨β, hβ, y, hyY, fun h => ((mem_erase_iff (nodup_erase hYnodup α)).mp hy).1 h.symm, rfl⟩

/-- Sumset bound (corrected proof §5): `|U+B| ≥ |U|+|B|-1` for nonempty
finite integer sets, as `|U| + |B| ≤ |S| + 1`. Chain argument in
min/max form: `u + min B` (`u ∈ U`) are `≤ max U + min B`;
`max U + b` (`b ∈ B`, `b ≠ min B`) are `> max U + min B`. Both
nonemptiness hypotheses are essential. -/
theorem sumset_count {U B : List Nat}
    (hUnodup : U.Nodup) (hBnodup : B.Nodup)
    (hUne : U ≠ []) (hBne : B ≠ []) :
    ∃ S : List Nat, S.Nodup ∧ U.length + B.length ≤ S.length + 1 ∧
      ∀ s ∈ S, ∃ u ∈ U, ∃ b ∈ B, s = u + b := by
  obtain ⟨α, hα, hαmax⟩ := exists_max_mem_nat hUne
  obtain ⟨β, hβ, hβmin⟩ := exists_min_mem_nat hBne
  obtain ⟨S, hS⟩ : ∃ S, S = U.map (fun u => u + β) ++
      (B.erase β).map (fun b => α + b) := ⟨_, rfl⟩
  refine ⟨S, ?_, ?_, ?_⟩
  · rw [hS]
    refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
    · apply nodup_map_of_inj hUnodup
      intro x _ y _ hxy
      simp only at hxy
      omega
    · apply nodup_map_of_inj (nodup_erase hBnodup β)
      intro x _ y _ hxy
      simp only at hxy
      omega
    · intro s hs t ht hcon
      rw [List.mem_map] at hs ht
      obtain ⟨u, hu, rfl⟩ := hs
      obtain ⟨b, hb, rfl⟩ := ht
      have hbB : b ∈ B := ((mem_erase_iff hBnodup).mp hb).2
      have hbβ : b ≠ β := ((mem_erase_iff hBnodup).mp hb).1
      have h1 : u ≤ α := hαmax u hu
      have h2 : β ≤ b := hβmin b hbB
      omega
  · rw [hS, List.length_append]
    simp only [List.length_map, List.length_erase_of_mem hβ]
    have hBlen : 1 ≤ B.length := List.length_pos_of_mem hβ
    omega
  · intro s hs
    rw [hS, List.mem_append] at hs
    rcases hs with hs | hs
    · rw [List.mem_map] at hs
      obtain ⟨u, hu, rfl⟩ := hs
      exact ⟨u, hu, β, hβ, rfl⟩
    · rw [List.mem_map] at hs
      obtain ⟨b, hb, rfl⟩ := hs
      exact ⟨α, hα, b, ((mem_erase_iff hBnodup).mp hb).2, by omega⟩

/-! ## Equation (4) -/

/-- Equation (4) of the corrected proof §5, abstract form:
for `Y` with `|Y| ≥ 2`, every `y ∈ Y` in `A`, `q < y < c`,
`2q-2h ≤ y ≤ 4h+2` (additive form), and nonempty nodup `Blist` with
every `b ∈ Blist` a subset sum of `X = A ∩ [1,q]` in the window
`4h-q ≤ b ≤ 2h` (additive form), `h ≥ 2|Y| + |B| - 4`, stated as
`2|Y| + |B| ≤ h + 4`.

Proof as in §5: each `σ ∈ (2∧Y) + B` lies in `[m, m+q]` (lower:
`σ ≥ 3q ≥ m`; upper: distinct `y₁,y₂ ≤ 4h+2` sum to `≤ 8h+3`, so
`σ ≤ 10h+3 ≤ 4q-3 ≤ m+q` using `5h ≤ 2q-3`), and its complement
`2m-σ ∈ H` is a hole, else the disjoint `X`-part, `y₁, y₂`, and `2m-σ`
sum to `2m`. The map `σ ↦ σ - m` injects `(2∧Y)+B` into the holes.
Endpoints: `σ = m` gives hole index `0` (`m ∉ A`); `σ = m+q` gives
index `q` (`c ∉ A`). -/
theorem eq4 {m q r c h : Nat} {A Y Blist : List Nat}
    (hm : m + r = 3 * q) (hc : c + r = 2 * q) (hr : r ≤ 2) (hq : 15 ≤ q)
    (_hA : A.Nodup) (hsafe : Safe m A)
    (hh : h = (Holes m q A).length) (hcon : 5 * h ≤ 2 * q - 3)
    (hYnodup : Y.Nodup) (hYlen : 2 ≤ Y.length)
    (hYmem : ∀ y ∈ Y, y ∈ A ∧ q < y ∧ y < c ∧ 2 * q ≤ 2 * h + y ∧
      y ≤ 4 * h + 2)
    (hBnodup : Blist.Nodup) (hBlen : 1 ≤ Blist.length)
    (hBmem : ∀ b ∈ Blist, SubsetSum (Xlist q A) b ∧ 4 * h ≤ q + b ∧
      b ≤ 2 * h) :
    2 * Y.length + Blist.length ≤ h + 4 := by
  have hcq : c + q = m := by omega
  obtain ⟨U, hUnodup, hUlen, hUmem⟩ := restricted_sum_count hYnodup hYlen
  have hUne : U ≠ [] := by
    intro h
    rw [h] at hUlen
    simp only [List.length_nil] at hUlen
    omega
  have hBne : Blist ≠ [] := by
    intro h
    rw [h] at hBlen
    simp at hBlen
  obtain ⟨S, hSnodup, hSlen, hSmem⟩ := sumset_count hUnodup hBnodup hUne hBne
  -- Every σ ∈ S lies in [m, m+q] and σ - m is a hole index.
  have hShole : ∀ σ ∈ S, σ ∈ (Holes m q A).map (fun d => m + d) := by
    intro σ hσ
    obtain ⟨u, hu, b, hb, rfl⟩ := hSmem σ hσ
    obtain ⟨y1, hy1, y2, hy2, hy12, rfl⟩ := hUmem u hu
    obtain ⟨hbsum, hbge, hble⟩ := hBmem b hb
    obtain ⟨W, hWnodup, hWsub, hWsum⟩ := hbsum
    have hy1' := hYmem y1 hy1
    have hy2' := hYmem y2 hy2
    have hWmem : ∀ x ∈ W, x ∈ A ∧ 1 ≤ x ∧ x ≤ q := by
      intro x hx
      have h := hWsub x hx
      rw [Xlist, List.mem_filter] at h
      exact ⟨h.1, of_decide_eq_true h.2⟩
    -- Range of σ = y1 + y2 + b.
    have hσlo : m ≤ y1 + y2 + b := by omega
    have hσhi : y1 + y2 + b ≤ m + q := by omega
    -- Complement t = 2m - σ ∈ [c, m] must be a hole.
    obtain ⟨t, ht⟩ : ∃ t, t = 2 * m - (y1 + y2 + b) := ⟨_, rfl⟩
    have htA : t ∉ A := by
      intro htmem
      apply hsafe (W ++ [y1, y2, t])
      · refine List.pairwise_append.mpr ⟨hWnodup, ?_, ?_⟩
        · have hne1 : y1 ≠ t := by omega
          have hne2 : y2 ≠ t := by omega
          simp [hy12, hne1, hne2]
        · intro x hx y hy hcon
          have hx' := hWmem x hx
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil,
            or_false] at hy
          rcases hy with rfl | rfl | rfl <;> omega
      · intro x hx
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · exact (hWmem x hx).1
        · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil,
            or_false] at hx
          rcases hx with rfl | rfl | rfl
          · exact hy1'.1
          · exact hy2'.1
          · exact htmem
      · rw [sum_append_nat, hWsum]
        simp only [List.sum_cons, List.sum_nil]
        omega
    -- σ = m + d with d = σ - m a hole index.
    rw [List.mem_map]
    refine ⟨y1 + y2 + b - m, ?_, by omega⟩
    rw [Holes, List.mem_filter]
    constructor
    · rw [List.mem_range]
      omega
    · apply decide_eq_true
      have heq : m - (y1 + y2 + b - m) = t := by omega
      rw [heq]
      exact htA
  have hle := length_le_of_nodup_subset hSnodup hShole
  simp only [List.length_map] at hle
  omega

/-! ## Element bounds for `Y(z)` (to apply equation (4) with `Y = Y(s)`) -/

/-- Every `y ∈ Y(z)` satisfies `2q-2h ≤ y ≤ z+2h+2` (corrected proof §3
upper-bound argument, §5 setup). This is the elementwise statement behind
equation (2)'s cardinality upper bound; `eq2` does not export it, so it is
proved here by the same pair-hole count: pairs of distinct indices in
`[z+1,q]` summing to `y` force holes there, and at most `h - ceil(z/2)`
holes lie there. -/
theorem ylist_element_bounds {m q r c h a z : Nat} {A : List Nat}
    (hm : m + r = 3 * q) (hc : c + r = 2 * q) (hr : r ≤ 2) (hq : 15 ≤ q)
    (_hA : A.Nodup) (_hAbounds : ∀ x ∈ A, 1 ≤ x ∧ x ≤ m)
    (hsafe : Safe m A) (_hcard : q + 2 ≤ A.length)
    (hh : h = (Holes m q A).length) (_ha : a = (Xlist q A).length)
    (hcon : 5 * h ≤ 2 * q - 3) (hzq : z ≤ q)
    (hzsum : SubsetSum (Xlist q A) z)
    {y : Nat} (hy : y ∈ Ylist q r z A) :
    2 * q ≤ 2 * h + y ∧ y ≤ z + 2 * h + 2 := by
  have hcq : c + q = m := by omega
  rw [Ylist, List.mem_filter] at hy
  have hyA : y ∈ A := hy.1
  have hybounds := of_decide_eq_true hy.2
  -- z ≤ 2h by equation (1), as in eq2.
  have hzsumE : SubsetSum (Elist c A) z := by
    refine subsetSum_mono ?_ hzsum
    intro x hx
    rw [Xlist, List.mem_filter] at hx
    have hxq : x ≤ q := (of_decide_eq_true hx.2).2
    rw [Elist, List.mem_filter]
    exact ⟨hx.1, decide_eq_true (by omega)⟩
  have hz2h : z ≤ 2 * h := by
    rcases eq1 hcq hsafe hzsumE (by omega) hh hcon with h1 | h1
    · exact h1
    · omega
  -- y is a subset sum of E, y ≤ 2q, y > q > 2h, so y ≥ 2q-2h.
  have hysumE : SubsetSum (Elist c A) y := by
    refine ⟨[y], by simp, ?_, by simp⟩
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    rw [Elist, List.mem_filter]
    exact ⟨hyA, decide_eq_true (by omega)⟩
  have hylo : 2 * q ≤ 2 * h + y := by
    rcases eq1 hcq hsafe hysumE (by omega) hh hcon with hle | hge
    · omega
    · omega
  refine ⟨hylo, ?_⟩
  -- t = holes in [0,z], ceil(z/2) ≤ t (as in eq2).
  obtain ⟨Tlist, hTlist⟩ : ∃ T, T = (List.range (z + 1)).filter
      (fun d => decide (m - d ∉ A)) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = Tlist.length := ⟨_, rfl⟩
  have htge : (z + 1) / 2 ≤ t := by
    have h := pair_holes (s := 0) (k := (z + 1) / 2) (L := 0) (Bnd := z)
      hcq hsafe hzsumE (by omega)
      (by intro i hi; constructor <;> omega)
    have heq : (List.range (z + 1)).filter (fun d => decide (0 ≤ d ∧ m - d ∉ A))
        = Tlist := by
      rw [hTlist]
      apply List.filter_congr
      intro d _
      simp
    rw [heq] at h
    omega
  -- Pair-hole count for y in [z+1, q]: k ≤ h - t.
  obtain ⟨k, hk⟩ : ∃ k, k = (y - 2 * z - 1) / 2 := ⟨_, rfl⟩
  have hkge : k ≤ h - t := by
    have hpair := pair_holes (s := z + 1) (k := k) (L := z + 1) (Bnd := q)
      hcq hsafe hysumE (Nat.le_refl q)
      (by intro i hi; constructor <;> omega)
    have hsplitH := length_filter_pred_add (p := fun d => d ≤ z)
      (Holes m q A)
    obtain ⟨H₁, hH₁⟩ : ∃ L, L = (Holes m q A).filter
        (fun d => decide (d ≤ z)) := ⟨_, rfl⟩
    obtain ⟨H₂, hH₂⟩ : ∃ L, L = (Holes m q A).filter
        (fun d => decide (¬ d ≤ z)) := ⟨_, rfl⟩
    rw [← hH₁, ← hH₂] at hsplitH
    have hH₁eq : H₁.length = t := by
      rw [ht]
      apply length_eq_of_nodup_subset_both
        (by rw [hH₁, Holes]; exact nodup_filter (nodup_filter (List.nodup_range _)))
        (by rw [hTlist]; exact nodup_filter (List.nodup_range _))
      · intro d hd
        rw [hH₁, Holes, List.mem_filter] at hd
        rw [List.mem_filter] at hd
        rw [hTlist, List.mem_filter]
        constructor
        · rw [List.mem_range]
          have hdz : d ≤ z := of_decide_eq_true hd.2
          omega
        · exact hd.1.2
      · intro d hd
        rw [hTlist, List.mem_filter] at hd
        rw [List.mem_range] at hd
        rw [hH₁, Holes, List.mem_filter]
        constructor
        · rw [List.mem_filter]
          exact ⟨by rw [List.mem_range]; omega, hd.2⟩
        · apply decide_eq_true
          omega
    have hH₂eq : H₂.length =
        ((List.range (q + 1)).filter
          (fun d => decide (z + 1 ≤ d ∧ m - d ∉ A))).length := by
      apply length_eq_of_nodup_subset_both
        (by rw [hH₂, Holes]; exact nodup_filter (nodup_filter (List.nodup_range _)))
        (nodup_filter (List.nodup_range _))
      · intro d hd
        rw [hH₂, Holes, List.mem_filter] at hd
        rw [List.mem_filter] at hd
        rw [List.mem_filter]
        refine ⟨hd.1.1, decide_eq_true ⟨?_, ?_⟩⟩
        · have hnot : ¬ d ≤ z := of_decide_eq_true hd.2
          omega
        · exact of_decide_eq_true hd.1.2
      · intro d hd
        rw [List.mem_filter] at hd
        have h2 := of_decide_eq_true hd.2
        rw [hH₂, Holes, List.mem_filter]
        constructor
        · rw [List.mem_filter]
          exact ⟨hd.1, decide_eq_true h2.2⟩
        · apply decide_eq_true
          omega
    omega
  omega

/-! ## §4 assembly: `q ≤ 3h+1`, small/large split -/

/-- The small entries of `X`: `A ∩ [1, min(q,h)]` via filtering `X`. -/
def SmallList (q h : Nat) (A : List Nat) : List Nat :=
  (Xlist q A).filter (fun x => decide (x ≤ h))

/-- Equation (1) dichotomy for subset sums of `X` (subset sums of `X` are
subset sums of `E` since `q < c`). -/
theorem dichotomy_X {m q r c h : Nat} {A : List Nat}
    (hm : m + r = 3 * q) (hc : c + r = 2 * q) (hr : r ≤ 2) (hq : 15 ≤ q)
    (hsafe : Safe m A) (hh : h = (Holes m q A).length)
    (hcon : 5 * h ≤ 2 * q - 3) :
    ∀ z, SubsetSum (Xlist q A) z → z ≤ 2 * q →
      z ≤ 2 * h ∨ 2 * q - 2 * h ≤ z := by
  intro z hz hzq
  have hcq : c + q = m := by omega
  have hzE : SubsetSum (Elist c A) z := by
    refine subsetSum_mono ?_ hz
    intro x hx
    rw [Xlist, List.mem_filter] at hx
    have hxq : x ≤ q := (of_decide_eq_true hx.2).2
    rw [Elist, List.mem_filter]
    exact ⟨hx.1, decide_eq_true (by omega)⟩
  exact eq1 hcq hsafe hzE hzq hh hcon

/-- Every entry of `X` is `≤ 2h` (equation (1) at singletons; the
alternative `x ≥ 2q-2h > q` is impossible since `2h < q`). -/
theorem xlist_entry_le {m q r c h : Nat} {A : List Nat}
    (hm : m + r = 3 * q) (hc : c + r = 2 * q) (hr : r ≤ 2) (hq : 15 ≤ q)
    (hsafe : Safe m A) (hh : h = (Holes m q A).length)
    (hcon : 5 * h ≤ 2 * q - 3)
    {x : Nat} (hx : x ∈ Xlist q A) : x ≤ 2 * h := by
  have hdich := dichotomy_X hm hc hr hq hsafe hh hcon
  rw [Xlist, List.mem_filter] at hx
  have hxq : x ≤ q := (of_decide_eq_true hx.2).2
  have hxX : x ∈ Xlist q A := by
    rw [Xlist, List.mem_filter]
    exact hx
  rcases hdich x (subsetSum_singleton_of_mem hxX) (by omega) with h1 | h1
  · exact h1
  · omega

/-- §4: `q ≤ 3h+1`. If `q > 3h+1`, every entry of `X` is `≤ 2h`, the
total `z_X` is `≤ 2h` by no-jump (`6h < 2q`), `ceil(z_X/2) ≥ a` by the
triangular bound, and equation (2) at `z_X` forces
`1 ≤ max(0, z_X + 4h - 2q + 3) ≤ max(0, 6h - 2q + 3)`, contradicting
`q > 3h+1`. -/
theorem q_le_three_h_add_one {m q r c h a : Nat} {A : List Nat}
    (hm : m + r = 3 * q) (hc : c + r = 2 * q) (hr : r ≤ 2) (hq : 15 ≤ q)
    (hA : A.Nodup) (hAbounds : ∀ x ∈ A, 1 ≤ x ∧ x ≤ m)
    (hsafe : Safe m A) (hcard : q + 2 ≤ A.length)
    (hh : h = (Holes m q A).length) (ha : a = (Xlist q A).length)
    (hcon : 5 * h ≤ 2 * q - 3) :
    q ≤ 3 * h + 1 := by
  by_cases hq3 : q ≤ 3 * h + 1
  · exact hq3
  · exfalso
    have hdich := dichotomy_X hm hc hr hq hsafe hh hcon
    have hXnodup : (Xlist q A).Nodup := by
      rw [Xlist]; exact nodup_filter hA
    have hXmem : ∀ x ∈ Xlist q A, 1 ≤ x ∧ x ≤ q := by
      intro x hx
      rw [Xlist, List.mem_filter] at hx
      exact of_decide_eq_true hx.2
    -- Total of X is ≤ 2h by no-jump with e = 2h.
    have htotal : (Xlist q A).sum ≤ 2 * h :=
      no_jump_subset_sum_le hdich (by omega) hXnodup (fun x hx => hx)
        (fun x hx => xlist_entry_le hm hc hr hq hsafe hh hcon hx)
    -- ceil(total/2) ≥ a.
    have htri := sum_ge_triangular a (Xlist q A) ha.symm hXnodup
      (fun x hx => (hXmem x hx).1)
    have hsumge : a ≤ (Xlist q A).sum := by
      have h : ∀ L : List Nat, (∀ x ∈ L, 1 ≤ x) → L.length ≤ L.sum := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons x t ih =>
          intro hpos
          have hx : 1 ≤ x := hpos x (by simp)
          have ht := ih (fun y hy => hpos y (by simp [hy]))
          simp only [List.length_cons, List.sum_cons]
          omega
      rw [ha]
      exact h (Xlist q A) (fun x hx => (hXmem x hx).1)
    have hceil : a ≤ ((Xlist q A).sum + 1) / 2 := by
      by_cases ha3 : 3 ≤ a
      · have h4a : a * 4 ≤ a * (a + 1) :=
          Nat.mul_le_mul_left a (by omega)
        omega
      · by_cases ha0 : a = 0
        · omega
        · by_cases ha1 : a = 1
          · omega
          · have ha2 : a = 2 := by omega
            subst ha2
            omega
    -- Equation (2) at z = total.
    have h2 := eq2 hm hc hr hq hA hAbounds hsafe hcard hh ha hcon
      (z := (Xlist q A).sum) (by omega) (subsetSum_self hXnodup)
    have hceilI : (a : Int) ≤ (((Xlist q A).sum + 1) / 2 : Nat) :=
      Int.ofNat_le.mpr hceil
    have h2lo := h2.1
    have h2hi := h2.2
    omega

/-- §4: every subset sum of the small entries is `≤ 2h`. -/
theorem subset_sum_small_le {m q r c h : Nat} {A : List Nat}
    (hm : m + r = 3 * q) (hc : c + r = 2 * q) (hr : r ≤ 2) (hq : 15 ≤ q)
    (_hA : A.Nodup) (hsafe : Safe m A)
    (hh : h = (Holes m q A).length) (hcon : 5 * h ≤ 2 * q - 3)
    {z : Nat} (hz : SubsetSum (SmallList q h A) z) : z ≤ 2 * h := by
  obtain ⟨B, hBnodup, hBsub, hBsum⟩ := hz
  rw [← hBsum]
  apply no_jump_subset_sum_le (e := h) (dichotomy_X hm hc hr hq hsafe hh hcon)
    (by omega) hBnodup
  · intro x hx
    have h := hBsub x hx
    rw [SmallList, List.mem_filter] at h
    exact h.1
  · intro x hx
    have h := hBsub x hx
    rw [SmallList, List.mem_filter] at h
    exact of_decide_eq_true h.2

/-- §4: a large entry plus any subset of the small entries is `≤ 2h`
(load-bearing in `w ≥ 2` and `w = 1`). -/
theorem large_add_small_le {m q r c h : Nat} {A B : List Nat} {l : Nat}
    (hm : m + r = 3 * q) (hc : c + r = 2 * q) (hr : r ≤ 2) (hq : 15 ≤ q)
    (_hA : A.Nodup) (hsafe : Safe m A)
    (hh : h = (Holes m q A).length) (hcon : 5 * h ≤ 2 * q - 3)
    (hlX : l ∈ Xlist q A) (hl : h < l)
    (hBnodup : B.Nodup) (hBsub : ∀ x ∈ B, x ∈ SmallList q h A) :
    l + B.sum ≤ 2 * h := by
  apply no_jump_large_add_le (dichotomy_X hm hc hr hq hsafe hh hcon)
    (by omega) hlX
    (xlist_entry_le hm hc hr hq hsafe hh hcon hlX) hBnodup
  · intro x hx
    have hmem := hBsub x hx
    rw [SmallList, List.mem_filter] at hmem
    exact hmem.1
  · intro hx
    have hmem := hBsub l hx
    rw [SmallList, List.mem_filter] at hmem
    have hxle : l ≤ h := of_decide_eq_true hmem.2
    omega
  · intro x hx
    have hmem := hBsub x hx
    rw [SmallList, List.mem_filter] at hmem
    exact of_decide_eq_true hmem.2

/-- §4: the small entries have at least `T+1` subset sums,
`T = p(p+1)/2`, `p = |small|` (doubled form). -/
theorem small_subset_sums_count {q h : Nat} {A : List Nat}
    (hA : A.Nodup) :
    ∃ S : List Nat, S.Nodup ∧
      (SmallList q h A).length * ((SmallList q h A).length + 1) + 2 ≤
        2 * S.length ∧
      ∀ z ∈ S, SubsetSum (SmallList q h A) z := by
  apply subset_sums_count _ _ rfl
  · rw [SmallList, Xlist]
    exact nodup_filter (nodup_filter hA)
  · intro x hx
    rw [SmallList, List.mem_filter] at hx
    have h1 := hx.1
    rw [Xlist, List.mem_filter] at h1
    exact (of_decide_eq_true h1.2).1

/-- Equation (4) applied to `Y = Y(s)` (corrected proof §5 setup), for any
subset sum `s` of `X` with `s ≤ q` and `s ≤ 2h` (in the proof `s` is the
greatest such subset sum; maximality is not needed for (4) itself and its
existence is not formalized here). The `Y`-element hypotheses of `eq4`
come from `ylist_element_bounds` plus `y ≤ q+s+1-r ≤ c-1`. -/
theorem eq4_ylist {m q r c h a s : Nat} {A Blist : List Nat}
    (hm : m + r = 3 * q) (hc : c + r = 2 * q) (hr : r ≤ 2) (hq : 15 ≤ q)
    (hA : A.Nodup) (hAbounds : ∀ x ∈ A, 1 ≤ x ∧ x ≤ m)
    (hsafe : Safe m A) (hcard : q + 2 ≤ A.length)
    (hh : h = (Holes m q A).length) (ha : a = (Xlist q A).length)
    (hcon : 5 * h ≤ 2 * q - 3) (hsq : s ≤ q) (hs2h : s ≤ 2 * h)
    (hssum : SubsetSum (Xlist q A) s)
    (hYlen : 2 ≤ (Ylist q r s A).length)
    (hBnodup : Blist.Nodup) (hBlen : 1 ≤ Blist.length)
    (hBmem : ∀ b ∈ Blist, SubsetSum (Xlist q A) b ∧ 4 * h ≤ q + b ∧
      b ≤ 2 * h) :
    2 * (Ylist q r s A).length + Blist.length ≤ h + 4 := by
  apply eq4 hm hc hr hq hA hsafe hh hcon
    (by rw [Ylist]; exact nodup_filter hA) hYlen _ hBnodup hBlen hBmem
  intro y hy
  have hyb := ylist_element_bounds hm hc hr hq hA hAbounds hsafe hcard hh ha
    hcon hsq hssum hy
  rw [Ylist, List.mem_filter] at hy
  have hybounds := of_decide_eq_true hy.2
  exact ⟨hy.1, by omega, by omega, hyb.1, by omega⟩

end Erdos361Eq4

#print axioms Erdos361Eq4.no_jump_subset_sum_le
#print axioms Erdos361Eq4.no_jump_large_add_le
#print axioms Erdos361Eq4.sum_ge_triangular
#print axioms Erdos361Eq4.subset_sums_count
#print axioms Erdos361Eq4.restricted_sum_count
#print axioms Erdos361Eq4.sumset_count
#print axioms Erdos361Eq4.eq4
#print axioms Erdos361Eq4.ylist_element_bounds
#print axioms Erdos361Eq4.q_le_three_h_add_one
#print axioms Erdos361Eq4.subset_sum_small_le
#print axioms Erdos361Eq4.large_add_small_le
#print axioms Erdos361Eq4.small_subset_sums_count
#print axioms Erdos361Eq4.eq4_ylist
