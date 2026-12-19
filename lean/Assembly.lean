import W

/-!
# Erdős #361 — Lean w=0 gap case + q≥23 assembly + statement port (Agent 15)

Attribution: respectful continuation of existing Erdős #361 research.
Cinna Davis's eventual exact formula and Section 4 restricted-sum argument,
Zhuang–Li–Cai–Yang §15 Question 3 (p. 56), Alon (1987), and Matijasevick
are prior work to be credited prominently in any public write-up; exact
applicability of Davis §4 to specific steps was not re-verified here.
Nothing claims novelty, priority, or a strongest known result, and nothing
implies collaboration or endorsement. AI assistance is disclosed: produced
with AI assistance, checked by the Lean kernel (build log alongside).

STATUS: on top of Agent 5 `Core.lean` (Lemma 1, equations (1)–(3)),
Agent 11 `Eq4.lean` (§4 infrastructure, equation (4)) and Agent 14
`W.lean` (`s` existence, `w ≥ 2` / `w = 1` cases), this file formalizes
the `w = 0` case of corrected proof §7 for `h ≥ 8`, the assembly at
`q ≥ 23`, and the statement port `q = ceil(m/3)`,
`H = [floor(2m/3), m]`, `h = |H \ A|`. The `q ≥ 15` computer-assisted
extension and finite ranges are separate computational results, not part
of this formalization. No `sorry`/`admit`/custom axioms in proved
material; see `#print axioms` at the end. Lean 4 core only (no Mathlib).

Formalization route for §7 (documented deviation from the manuscript's
sorted-excess presentation, same mathematical content): subset sums of
the small entries avoid `[2p-1, 2h+1-2p]` (equation (3)). For `p ≥ 7`
the `T+1` subset-sum count already exceeds the `4p-2` allowed values.
For `p ≤ 6` a gap-cover lemma (max-removal induction; the removed
elements `R` are the larger entries, giving the per-index excess bound
`(p-k+1)(x_k-k) ≤ E` in raw inequality form) gives a covering radius
`G ≤ 2h+3-4p`, and the doubled point `t = 4h+3-4p` then forces a
subset sum inside the forbidden interval. The single exceptional pair
`p = 5, h = 8` (where `2h+3-4p < 0`) is closed by equation (4), as in
the corrected proof. Agent 14's §6 repair (`p=3, h=5, x=6` in `w=1`)
is inherited unchanged via `W.lean`.
-/

namespace Erdos361Assembly

open Erdos361Core Erdos361Eq4 Erdos361W

/-! ## Gap-cover lemma -/

/-- Sum of `y - x` over a list of elements `> x`, plus `length * x`,
is the original sum. -/
theorem sum_map_sub_add (x : Nat) :
    ∀ L : List Nat, (∀ y ∈ L, x < y) →
      (L.map (fun y => y - x)).sum + L.length * x = L.sum
  | [], _ => by simp
  | a :: t, h => by
      have ha : x < a := h a (by simp)
      have ih := sum_map_sub_add x t (fun y hy => h y (by simp [hy]))
      simp only [List.map_cons, List.sum_cons, List.length_cons,
        Nat.succ_mul]
      omega

/-- Adjoining an element not in the ambient list to a subset sum. -/
theorem subsetSum_cons_of_not_mem {L : List Nat} {x z : Nat}
    (hxL : x ∈ L) (hLnodup : L.Nodup)
    (hz : SubsetSum (L.erase x) z) : SubsetSum L (x + z) := by
  obtain ⟨B, hBnodup, hBsub, hBsum⟩ := hz
  refine ⟨x :: B, ?_, ?_, by simp [List.sum_cons, hBsum]⟩
  · rw [List.nodup_cons]
    refine ⟨?_, hBnodup⟩
    intro hxB
    have := hBsub x hxB
    exact ((mem_erase_iff hLnodup).mp this).1 rfl
  · intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hxL
    · exact ((mem_erase_iff hLnodup).mp (hBsub y hy)).2

/-- Gap covering, max-removal form. `L` is the list of the `k` smallest
entries, `R` the `p-k` larger entries already removed; the hypothesis
`hd` is the per-index arithmetic of corrected proof §7 in raw form:
cap `x ≤ C`, prefix triangular bound `(k-1)k ≤ 2s'`, removed-elements
bound `(p-k)(p-k+1) + 2(p-k)x ≤ 2·rsum` (distinct integers `> x`), and
total `s' + x + rsum ≤ 2h` together force `x ≤ s' + G0`, i.e. the gap
`x - s'` at this step is at most `G0`. Conclusion: some `G ≤ G0` such
that the doubled intervals `[2z, 2z+2G]` over subset sums `z` of `L`
cover `[0, 2(L.sum + G)]` (the integer form of the §7 gap lemma). -/
theorem gap_cover (p C G0 h : Nat)
    (hd : ∀ k x s' rsum : Nat, 1 ≤ k → k ≤ p → k ≤ x → x ≤ C →
      (k - 1) * k ≤ 2 * s' →
      (p - k) * (p - k + 1) + 2 * ((p - k) * x) ≤ 2 * rsum →
      s' + x + rsum ≤ 2 * h → x ≤ s' + G0) :
    ∀ (n : Nat) (L R : List Nat), L.length = n →
      L.length + R.length = p → L.Nodup → R.Nodup →
      (∀ x ∈ L, 1 ≤ x ∧ x ≤ C) → (∀ r ∈ R, ∀ x ∈ L, x < r) →
      L.sum + R.sum ≤ 2 * h →
      ∃ G, G ≤ G0 ∧ ∀ t, t ≤ 2 * (L.sum + G) →
        ∃ z, SubsetSum L z ∧ 2 * z ≤ t ∧ t ≤ 2 * z + 2 * G
  | 0, L, _R, hlen, _hlenp, _hLnodup, _hRnodup, _hLmem, _hRgt, _htot => by
      have hL : L = [] := List.length_eq_zero.mp hlen
      refine ⟨0, Nat.zero_le _, fun t ht => ?_⟩
      rw [hL] at ht ⊢
      simp only [List.sum_nil] at ht
      exact ⟨0, subsetSum_zero [], by omega, by omega⟩
  | n + 1, L, R, hlen, hlenp, hLnodup, hRnodup, hLmem, hRgt, htot => by
      have hLne : L ≠ [] := by
        intro hh
        rw [hh] at hlen
        simp at hlen
      obtain ⟨x, hxL, hxmax⟩ := exists_max_mem_nat hLne
      have hxmem := hLmem x hxL
      have hL'len : (L.erase x).length = n := by
        rw [List.length_erase_of_mem hxL]; omega
      have hsum := sum_erase_add_of_mem hxL
      -- Induction hypothesis for the rest, with `x` moved to `R`.
      obtain ⟨G', hG'le, hcover'⟩ := gap_cover p C G0 h hd n (L.erase x)
        (x :: R) hL'len
        (by simp only [List.length_cons]; omega)
        (nodup_erase hLnodup x)
        (by
          rw [List.nodup_cons]
          refine ⟨?_, hRnodup⟩
          intro hxR
          have := hRgt x hxR x hxL
          omega)
        (fun y hy => hLmem y ((mem_erase_iff hLnodup).mp hy).2)
        (by
          intro r hr y hy
          simp only [List.mem_cons] at hr
          have hyL : y ∈ L := ((mem_erase_iff hLnodup).mp hy).2
          rcases hr with hrx | hr
          · rw [hrx]
            have hyne : y ≠ x := ((mem_erase_iff hLnodup).mp hy).1
            have := hxmax y hyL
            omega
          · exact hRgt r hr y hyL)
        (by simp only [List.sum_cons]; omega)
      -- The gap at this step: `x ≤ (L.erase x).sum + G0` via `hd`.
      have hk_le_x : n + 1 ≤ x := by
        have hle := length_le_of_nodup_subset
          (l := L.map (fun y => y - 1)) (m := List.range x)
          (nodup_map_of_inj hLnodup (by
            intro u hu v hv huv
            have hu1 := (hLmem u hu).1
            have hv1 := (hLmem v hv).1
            omega))
          (by
            intro y hy
            rw [List.mem_map] at hy
            obtain ⟨u, hu, rfl⟩ := hy
            rw [List.mem_range]
            have hu1 := (hLmem u hu).1
            have := hxmax u hu
            omega)
        simp only [List.length_map, List.length_range] at hle
        omega
      have htri : n * (n + 1) ≤ 2 * (L.erase x).sum :=
        sum_ge_triangular n (L.erase x) hL'len (nodup_erase hLnodup x)
          (fun y hy =>
            (hLmem y ((mem_erase_iff hLnodup).mp hy).2).1)
      have hRlen : R.length = p - (n + 1) := by omega
      have hRbound :
          (p - (n + 1)) * (p - (n + 1) + 1) + 2 * ((p - (n + 1)) * x)
            ≤ 2 * R.sum := by
        have hmap := sum_map_sub_add x R (fun r hr => hRgt r hr x hxL)
        have htriR := sum_ge_triangular R.length
          (R.map (fun y => y - x)) (by simp)
          (nodup_map_of_inj hRnodup (by
            intro u hu v hv huv
            have hu' := hRgt u hu x hxL
            have hv' := hRgt v hv x hxL
            omega))
          (by
            intro y hy
            rw [List.mem_map] at hy
            obtain ⟨r, hr, rfl⟩ := hy
            have := hRgt r hr x hxL
            omega)
        rw [hRlen] at hmap htriR
        omega
      have htri' : (n + 1 - 1) * (n + 1) ≤ 2 * (L.erase x).sum := by
        have heq : (n + 1 - 1) * (n + 1) = n * (n + 1) := by simp
        rw [heq]; exact htri
      have hgap : x ≤ (L.erase x).sum + G0 :=
        hd (n + 1) x (L.erase x).sum R.sum (by omega) (by omega)
          hk_le_x hxmem.2 htri' hRbound (by omega)
      -- Cover with `G = max G' (x - (L.erase x).sum)`.
      refine ⟨max G' (x - (L.erase x).sum), by omega, fun t ht => ?_⟩
      have hG' : G' ≤ max G' (x - (L.erase x).sum) := Nat.le_max_left _ _
      have hGx : x ≤ (L.erase x).sum + max G' (x - (L.erase x).sum) := by
        have := Nat.le_max_right G' (x - (L.erase x).sum)
        omega
      by_cases ht1 : t ≤ 2 * ((L.erase x).sum + G')
      · obtain ⟨z, hz, hz1, hz2⟩ := hcover' t ht1
        exact ⟨z, subsetSum_mono
          (fun y hy => ((mem_erase_iff hLnodup).mp hy).2) hz,
          hz1, by omega⟩
      · by_cases ht2 : t ≤ 2 * ((L.erase x).sum
            + max G' (x - (L.erase x).sum))
        · -- `z = (L.erase x).sum` covers the enlarged-radius remainder.
          refine ⟨(L.erase x).sum, subsetSum_mono
            (fun y hy => ((mem_erase_iff hLnodup).mp hy).2)
            (subsetSum_self (nodup_erase hLnodup x)), by omega, by omega⟩
        · by_cases ht3 : t - 2 * x ≤ 2 * ((L.erase x).sum + G')
          · obtain ⟨z, hz, hz1, hz2⟩ := hcover' (t - 2 * x) ht3
            refine ⟨x + z, subsetSum_cons_of_not_mem hxL hLnodup hz,
              by omega, by omega⟩
          · -- `z = L.sum` covers the top remainder.
            refine ⟨L.sum, subsetSum_self hLnodup, by omega, by omega⟩

/-! ## Case w = 0, h ≥ 8 (corrected proof §7) -/

theorem w_eq_zero_false {m q r c h a : Nat} {A : List Nat}
    (hm : m + r = 3 * q) (hc : c + r = 2 * q) (hr : r ≤ 2) (hq : 15 ≤ q)
    (hA : A.Nodup) (hAbounds : ∀ x ∈ A, 1 ≤ x ∧ x ≤ m)
    (hsafe : Safe m A) (hcard : q + 2 ≤ A.length)
    (hh : h = (Holes m q A).length) (ha : a = (Xlist q A).length)
    (hcon : 5 * h ≤ 2 * q - 3) (hh8 : 8 ≤ h)
    (hw : (LargeList q h A).length = 0) : False := by
  obtain ⟨p, hp⟩ : ∃ p, p = (SmallList q h A).length := ⟨_, rfl⟩
  have hpa : p = a := by
    have := small_add_large_length q h A
    omega
  obtain ⟨s, hs⟩ : ∃ s, s = (SmallList q h A).sum := ⟨_, rfl⟩
  have hsmall_nodup : (SmallList q h A).Nodup := small_nodup hA
  have hsmall_mem : ∀ x ∈ SmallList q h A, 1 ≤ x ∧ x ≤ h ∧ x ≤ q := by
    intro x hx
    have hxX := (mem_smallList.mp hx).1
    have hxh := (mem_smallList.mp hx).2
    have := mem_xlist_bounds hxX
    omega
  have hsself : SubsetSum (SmallList q h A) s := by
    rw [hs]; exact subsetSum_self hsmall_nodup
  have hs2h : s ≤ 2 * h :=
    subset_sum_small_le hm hc hr hq hA hsafe hh hcon hsself
  have hstri : p * (p + 1) ≤ 2 * s := by
    have := sum_ge_triangular p (SmallList q h A) hp.symm hsmall_nodup
      (fun y hy => (hsmall_mem y hy).1)
    omega
  -- Entry cap `x ≤ 2p - 2` from equation (2) at singletons (§7).
  have hcap : ∀ x ∈ SmallList q h A, x ≤ 2 * p - 2 := by
    intro x hx
    have hxX : x ∈ Xlist q A := (mem_smallList.mp hx).1
    have h2 := eq2 hm hc hr hq hA hAbounds hsafe hcard hh ha hcon
      (z := x) (hsmall_mem x hx).2.2 (subsetSum_singleton_of_mem hxX)
    have h1 := h2.1
    have h2' := h2.2
    have hxh := (hsmall_mem x hx).2.1
    omega
  -- `p = 0` is ruled out by equation (2) at `z = 0` (§7).
  have hp2 : 2 ≤ p := by
    by_cases hp0 : p = 0
    · exfalso
      have h2 := eq2 hm hc hr hq hA hAbounds hsafe hcard hh ha hcon
        (z := 0) (by omega) (subsetSum_zero _)
      have h1 := h2.1
      have h2' := h2.2
      omega
    · have hne : SmallList q h A ≠ [] := by
        intro hnil
        apply hp0
        rw [hp, hnil]
        simp
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil (SmallList q h A) hne
      have hx1 := (hsmall_mem x hx).1
      have hxcap := hcap x hx
      omega
  -- Forbidden interval: no subset sum in `[2p-1, 2h+1-2p]` (eq. (3)).
  have hforbid : ∀ z, SubsetSum (SmallList q h A) z →
      z ≤ 2 * p - 2 ∨ 2 * h + 2 - 2 * p ≤ z := by
    intro z hz
    by_cases hzle : z ≤ 2 * p - 2
    · exact Or.inl hzle
    · right
      have hz2h : z ≤ 2 * h :=
        subset_sum_small_le hm hc hr hq hA hsafe hh hcon hz
      have hzX : SubsetSum (Xlist q A) z :=
        subsetSum_mono (fun y hy => (mem_smallList.mp hy).1) hz
      have h3 := eq3 hm hc hr hq hA hAbounds hsafe hcard hh ha hcon
        (z := z) (by omega) hzX (by omega)
      omega
  have hs_gt : 2 * p - 2 < s := by
    by_cases hp4 : 4 ≤ p
    · have h1 : p * 4 ≤ p * p := Nat.mul_le_mul_left p hp4
      have h2 : p * (p + 1) = p * p + p := by
        rw [Nat.mul_add, Nat.mul_one]
      omega
    · have : p = 2 ∨ p = 3 := by omega
      rcases this with rfl | rfl <;> omega
  have hs_high : 2 * h + 2 - 2 * p ≤ s := by
    rcases hforbid s hsself with h1 | h1
    · omega
    · exact h1
  by_cases hp7 : 7 ≤ p
  · -- `p ≥ 7`: subset-sum count exceeds the allowed values.
    obtain ⟨S, hSnodup, hSlen, hSmem⟩ :=
      small_subset_sums_count (q := q) (h := h) hA
    rw [← hp] at hSlen
    have hallow_len :
        (List.range (2 * p - 1) ++
          (List.range (2 * p - 1)).map (fun i => 2 * h + 2 - 2 * p + i)
        ).length = 4 * p - 2 := by
      simp only [List.length_append, List.length_map, List.length_range]
      omega
    have hSle : S.length ≤ 4 * p - 2 := by
      rw [← hallow_len]
      apply length_le_of_nodup_subset hSnodup
      intro z hz
      have hzsum := hSmem z hz
      have hz2h : z ≤ 2 * h :=
        subset_sum_small_le hm hc hr hq hA hsafe hh hcon hzsum
      rw [List.mem_append]
      rcases hforbid z hzsum with h1 | h1
      · left
        rw [List.mem_range]
        omega
      · right
        rw [List.mem_map]
        exact ⟨z - (2 * h + 2 - 2 * p), by
          rw [List.mem_range]; omega, by omega⟩
    have hmul : p * 8 ≤ p * (p + 1) :=
      Nat.mul_le_mul_left p (by omega)
    omega
  · -- `p ≤ 6`.
    by_cases hspecial : p = 5 ∧ h = 8
    · -- Exceptional pair `p = 5, h = 8`: equation (4) (§7).
      obtain ⟨rfl, rfl⟩ := hspecial
      have hs15 : 15 ≤ s := by omega
      have hq25 : q ≤ 25 := by
        have := q_le_three_h_add_one hm hc hr hq hA hAbounds hsafe hcard
          hh ha hcon
        omega
      have hsX : SubsetSum (Xlist q A) s :=
        subsetSum_mono (fun y hy => (mem_smallList.mp hy).1) hsself
      have hYlen : 4 ≤ (Ylist q r s A).length := by
        have h2 := eq2 hm hc hr hq hA hAbounds hsafe hcard hh ha hcon
          (z := s) (by omega) hsX
        have h1 := h2.1
        omega
      obtain ⟨S, hSnodup, hSlen, hSmem⟩ :=
        small_subset_sums_count (q := q) (h := 8) hA
      rw [← hp] at hSlen
      obtain ⟨Blist, hBlist⟩ : ∃ B, B =
          S.filter (fun z => decide (10 ≤ z)) := ⟨_, rfl⟩
      have hBnodup : Blist.Nodup := by
        rw [hBlist]; exact nodup_filter hSnodup
      have hBlen : 6 ≤ Blist.length := by
        have hsplit := length_filter_pred_add (p := fun z => 10 ≤ z) S
        have hlow : (S.filter (fun z => decide (¬ 10 ≤ z))).length
            ≤ 10 := by
          have hle := length_le_of_nodup_subset
            (l := S.filter (fun z => decide (¬ 10 ≤ z)))
            (m := List.range 10) (nodup_filter hSnodup) (by
              intro z hz
              rw [List.mem_filter] at hz
              rw [List.mem_range]
              have := of_decide_eq_true hz.2
              omega)
          simpa using hle
        rw [hBlist]
        omega
      have hBmem : ∀ b ∈ Blist, SubsetSum (Xlist q A) b ∧
          4 * 8 ≤ q + b ∧ b ≤ 2 * 8 := by
        intro b hb
        rw [hBlist, List.mem_filter] at hb
        have hb10 : 10 ≤ b := of_decide_eq_true hb.2
        have hbsum := hSmem b hb.1
        have hble : b ≤ s := by
          rw [hs]
          exact subsetSum_le_sum hsmall_nodup hbsum
        exact ⟨subsetSum_mono (fun y hy => (mem_smallList.mp hy).1)
          hbsum, by omega, by omega⟩
      have h4 := eq4_ylist hm hc hr hq hA hAbounds hsafe hcard hh ha
        hcon (s := s) (by omega) (by omega) hsX (by omega)
        hBnodup (by omega) hBmem
      omega
    · -- Gap covering with radius `G ≤ 2h + 3 - 4p`.
      have hd : ∀ k x s' rsum : Nat, 1 ≤ k → k ≤ p → k ≤ x →
          x ≤ 2 * p - 2 → (k - 1) * k ≤ 2 * s' →
          (p - k) * (p - k + 1) + 2 * ((p - k) * x) ≤ 2 * rsum →
          s' + x + rsum ≤ 2 * h → x ≤ s' + (2 * h + 3 - 4 * p) := by
        intro k x s' rsum hk1 hkp hkx hxC htri hR htot
        have hple : p * (p + 1) ≤ 4 * h := by omega
        have hpcases : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by
          omega
        rcases hpcases with rfl | rfl | rfl | rfl | rfl <;>
          (have hkcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
              k = 6 := by omega;
           rcases hkcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
           omega)
      obtain ⟨G, hGle, hcover⟩ := gap_cover p (2 * p - 2)
        (2 * h + 3 - 4 * p) h hd p (SmallList q h A) [] hp.symm
        (by simp [hp]) hsmall_nodup (by simp)
        (fun x hx => ⟨(hsmall_mem x hx).1, hcap x hx⟩)
        (fun r hr => by simp at hr)
        (by simp only [List.sum_nil, Nat.add_zero]; omega)
      obtain ⟨z, hzsum, hz1, hz2⟩ := hcover (4 * h + 3 - 4 * p) (by
        rw [← hs]; omega)
      rcases hforbid z hzsum with h1 | h1 <;> omega

/-! ## Assembly at q ≥ 23 (internal `m + r = 3q` form) -/

theorem omission_bound_internal {m q r c : Nat} {A : List Nat}
    (hm : m + r = 3 * q) (hc : c + r = 2 * q) (hr : r ≤ 2)
    (hq : 23 ≤ q) (hA : A.Nodup)
    (hAbounds : ∀ x ∈ A, 1 ≤ x ∧ x ≤ m) (hsafe : Safe m A)
    (hcard : q + 2 ≤ A.length) :
    2 * q - 3 < 5 * (Holes m q A).length := by
  by_cases hcon : 5 * (Holes m q A).length ≤ 2 * q - 3
  · exfalso
    obtain ⟨h, hh⟩ : ∃ h, h = (Holes m q A).length := ⟨_, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a, a = (Xlist q A).length := ⟨_, rfl⟩
    have hcon' : 5 * h ≤ 2 * q - 3 := by omega
    have hh8 : 8 ≤ h := by
      have := q_le_three_h_add_one hm hc hr (by omega) hA hAbounds
        hsafe hcard hh ha hcon'
      omega
    by_cases hw0 : (LargeList q h A).length = 0
    · exact w_eq_zero_false hm hc hr (by omega) hA hAbounds hsafe hcard
        hh ha hcon' hh8 hw0
    · by_cases hw1 : (LargeList q h A).length = 1
      · exact w_eq_one_false hm hc hr (by omega) hA hAbounds hsafe hcard
          hh ha hcon' hw1
      · exact w_ge_two_false hm hc hr (by omega) hA hAbounds hsafe hcard
          hh ha hcon' (by omega)
  · omega

/-! ## Statement port: `q = ceil(m/3)`, `H = [floor(2m/3), m]` -/

/-- `ceil(m/3)` for natural `m`. -/
def qOf (m : Nat) : Nat := (m + 2) / 3

/-- Main theorem, corrected proof statement: `q = ceil(m/3) ≥ 23`,
`H = [floor(2m/3), m]`, `A ⊆ {1,…,m}` nodup, safe (no nodup sublist
sums to `2m`), `|A| ≥ q+2` imply `5h > 2q - 3` for
`h = |H \ A|`, equivalently `h ≥ ceil((2q-2)/5)`. -/
theorem omission_bound (m : Nat) (A : List Nat) (hq : 23 ≤ qOf m)
    (hA : A.Nodup) (hAbounds : ∀ x ∈ A, 1 ≤ x ∧ x ≤ m)
    (hsafe : Safe m A) (hcard : qOf m + 2 ≤ A.length) :
    2 * qOf m - 3 <
      5 * ((Hlist ((2 * m) / 3) (qOf m)).filter
        (fun x => decide (x ∉ A))).length ∧
    (2 * qOf m - 2 + 4) / 5 ≤
      ((Hlist ((2 * m) / 3) (qOf m)).filter
        (fun x => decide (x ∉ A))).length := by
  obtain ⟨q, hqdef⟩ : ∃ q, q = qOf m := ⟨_, rfl⟩
  obtain ⟨r, hrdef⟩ : ∃ r, r = 3 * q - m := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c, c = m - q := ⟨_, rfl⟩
  have hq' : q = (m + 2) / 3 := hqdef
  have hm : m + r = 3 * q := by omega
  have hc : c + r = 2 * q := by omega
  have hr : r ≤ 2 := by omega
  have hcq : c + q = m := by omega
  have hc_floor : c = (2 * m) / 3 := by omega
  have hmain := omission_bound_internal hm hc hr (by omega) hA hAbounds
    hsafe (by omega)
  have hholes := holes_length_eq m q c A hcq
  rw [hc_floor] at hholes
  rw [← hqdef]
  constructor <;> omega

end Erdos361Assembly

#print axioms Erdos361Assembly.gap_cover
#print axioms Erdos361Assembly.w_eq_zero_false
#print axioms Erdos361Assembly.omission_bound_internal
#print axioms Erdos361Assembly.omission_bound
