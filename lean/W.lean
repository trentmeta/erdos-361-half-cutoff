import Eq4

/-!
# Erdős #361 — Lean s existence/maximality + w≥2 / w=1 assembly (Agent 14)

Attribution: respectful continuation of existing Erdős #361 research.
Cinna Davis's eventual exact formula and Section 4 restricted-sum argument,
Zhuang–Li–Cai–Yang §15 Question 3 (p. 56), Alon (1987), and Matijasevick
are prior work to be credited prominently in any public write-up; exact
applicability of Davis §4 to specific steps was not re-verified here.
Nothing claims novelty, priority, or a strongest known result, and nothing
implies collaboration or endorsement. AI assistance is disclosed: produced
with AI assistance, checked by the Lean kernel (build log alongside).

STATUS: on top of Agent 5 `Core.lean` (Lemma 1, equations (1)–(3)) and
Agent 11 `Eq4.lean` (§4 infrastructure, equation (4)), this file formalizes
existence/maximality of `s` (greatest subset sum of `X` with `s ≤ q`) and
the `w ≥ 2` and `w = 1` cases of corrected proof §6. It does NOT prove the
main omission-bound theorem: `w = 0`, final assembly at `q ≥ 23`, and the
statement port remain UNRESOLVED. No `sorry`/`admit`/custom axioms in proved
material; see `#print axioms` at the end. Lean 4 core only (no Mathlib).
-/

namespace Erdos361W

open Erdos361Core Erdos361Eq4

/-! ## s existence / maximality -/

/-- Greatest subset sum of `X` bounded by `q` exists (0 is a subset sum).
Bounded induction on `q`; classical case split on whether `q+1` itself is
a subset sum. Maximality is over subset sums `≤ q` only, exactly as §5. -/
theorem exists_greatest_subset_sum_le (X : List Nat) :
    ∀ q : Nat, ∃ s, s ≤ q ∧ SubsetSum X s ∧
      ∀ z, z ≤ q → SubsetSum X z → z ≤ s
  | 0 => ⟨0, Nat.le_refl 0, subsetSum_zero X, fun z hz _ => hz⟩
  | q + 1 => by
      by_cases hq1 : SubsetSum X (q + 1)
      · exact ⟨q + 1, Nat.le_refl _, hq1, fun z hz _ => hz⟩
      · obtain ⟨s, hsle, hssum, hsmax⟩ := exists_greatest_subset_sum_le X q
        refine ⟨s, by omega, hssum, fun z hz hzsum => ?_⟩
        by_cases hzq : z ≤ q
        · exact hsmax z hzq hzsum
        · have : z = q + 1 := by omega
          exact absurd (this ▸ hzsum) hq1

/-! ## Large entries and split bookkeeping -/

/-- Large entries of `X`: those `> h`, as the complementary filter to
`SmallList` so `length_filter_pred_add` applies verbatim. -/
def LargeList (q h : Nat) (A : List Nat) : List Nat :=
  (Xlist q A).filter (fun x => decide (¬ x ≤ h))

theorem mem_largeList {q h : Nat} {A : List Nat} {x : Nat} :
    x ∈ LargeList q h A ↔ x ∈ Xlist q A ∧ h < x := by
  rw [LargeList, List.mem_filter]
  constructor
  · intro hx
    exact ⟨hx.1, by have := of_decide_eq_true hx.2; omega⟩
  · intro hx
    exact ⟨hx.1, decide_eq_true (by omega)⟩

theorem mem_smallList {q h : Nat} {A : List Nat} {x : Nat} :
    x ∈ SmallList q h A ↔ x ∈ Xlist q A ∧ x ≤ h := by
  rw [SmallList, List.mem_filter]
  constructor
  · intro hx
    exact ⟨hx.1, of_decide_eq_true hx.2⟩
  · intro hx
    exact ⟨hx.1, decide_eq_true hx.2⟩

theorem small_add_large_length (q h : Nat) (A : List Nat) :
    (SmallList q h A).length + (LargeList q h A).length =
      (Xlist q A).length :=
  length_filter_pred_add (p := fun x => x ≤ h) (Xlist q A)

theorem xlist_nodup {q : Nat} {A : List Nat} (hA : A.Nodup) :
    (Xlist q A).Nodup := by
  rw [Xlist]; exact nodup_filter hA

theorem small_nodup {q h : Nat} {A : List Nat} (hA : A.Nodup) :
    (SmallList q h A).Nodup := by
  rw [SmallList]; exact nodup_filter (xlist_nodup hA)

theorem large_nodup {q h : Nat} {A : List Nat} (hA : A.Nodup) :
    (LargeList q h A).Nodup := by
  rw [LargeList]; exact nodup_filter (xlist_nodup hA)

theorem mem_xlist_bounds {q : Nat} {A : List Nat} {x : Nat}
    (hx : x ∈ Xlist q A) : 1 ≤ x ∧ x ≤ q := by
  rw [Xlist, List.mem_filter] at hx
  exact of_decide_eq_true hx.2

/-- A large entry plus a subset sum of the small entries is a subset sum
of `X` (witness: adjoin the large entry; it is not among the small ones). -/
theorem subsetSum_large_add_small {q h : Nat} {A : List Nat} {l t : Nat}
    (hl : l ∈ LargeList q h A) (ht : SubsetSum (SmallList q h A) t) :
    SubsetSum (Xlist q A) (l + t) := by
  obtain ⟨B, hBnodup, hBsub, hBsum⟩ := ht
  have hlX : l ∈ Xlist q A := (mem_largeList.mp hl).1
  have hlh : h < l := (mem_largeList.mp hl).2
  refine ⟨l :: B, ?_, ?_, by simp [List.sum_cons, hBsum]⟩
  · rw [List.nodup_cons]
    refine ⟨?_, hBnodup⟩
    intro hlB
    have := (mem_smallList.mp (hBsub l hlB)).2
    omega
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hlX
    · exact (mem_smallList.mp (hBsub x hx)).1

/-- Nodup list of naturals inside `[lo, hi]` has length `≤ hi - lo + 1`
(stated additively: `length + lo ≤ hi + 1`, no truncation). -/
theorem length_add_le_of_mem_interval {L : List Nat} {lo hi : Nat}
    (hL : L.Nodup) (hlohi : lo ≤ hi)
    (hmem : ∀ b ∈ L, lo ≤ b ∧ b ≤ hi) :
    L.length + lo ≤ hi + 1 := by
  have h := length_le_of_nodup_subset
    (l := L.map (fun b => b - lo)) (m := List.range (hi - lo + 1))
    (nodup_map_of_inj hL (by
      intro x hx y hy hxy
      have hx' := hmem x hx
      have hy' := hmem y hy
      change x - lo = y - lo at hxy
      omega))
    (by
      intro y hy
      rw [List.mem_map] at hy
      obtain ⟨b, hb, rfl⟩ := hy
      rw [List.mem_range]
      have hb' := hmem b hb
      omega)
  simp only [List.length_map, List.length_range] at h
  omega

/-! ## Common setup consequences

Under the contrary assumption `5h ≤ 2q-3`, `q ≥ 15`: `h ≥ 5`, the greatest
subset sum `s ≤ q` of `X` satisfies `s ≤ 2h`, and every subset sum of `X`
that is `≤ 2h` is `≤ s` (maximality, since `2h < q`). -/
theorem setup_s {m q r c h a : Nat} {A : List Nat}
    (hm : m + r = 3 * q) (hc : c + r = 2 * q) (hr : r ≤ 2) (hq : 15 ≤ q)
    (hA : A.Nodup) (hAbounds : ∀ x ∈ A, 1 ≤ x ∧ x ≤ m)
    (hsafe : Safe m A) (hcard : q + 2 ≤ A.length)
    (hh : h = (Holes m q A).length) (ha : a = (Xlist q A).length)
    (hcon : 5 * h ≤ 2 * q - 3) :
    5 ≤ h ∧ ∃ s, s ≤ q ∧ SubsetSum (Xlist q A) s ∧ s ≤ 2 * h ∧
      ∀ z, SubsetSum (Xlist q A) z → z ≤ 2 * h → z ≤ s := by
  have hq3h : q ≤ 3 * h + 1 :=
    q_le_three_h_add_one hm hc hr hq hA hAbounds hsafe hcard hh ha hcon
  obtain ⟨s, hsq, hssum, hsmax⟩ := exists_greatest_subset_sum_le (Xlist q A) q
  have hs2h : s ≤ 2 * h := by
    rcases dichotomy_X hm hc hr hq hsafe hh hcon s hssum (by omega) with h1 | h1
    · exact h1
    · omega
  exact ⟨by omega, s, hsq, hssum, hs2h,
    fun z hz hz2h => hsmax z (by omega) hz⟩

/-! ## Case w ≥ 2 (corrected proof §6) -/

theorem w_ge_two_false {m q r c h a : Nat} {A : List Nat}
    (hm : m + r = 3 * q) (hc : c + r = 2 * q) (hr : r ≤ 2) (hq : 15 ≤ q)
    (hA : A.Nodup) (hAbounds : ∀ x ∈ A, 1 ≤ x ∧ x ≤ m)
    (hsafe : Safe m A) (hcard : q + 2 ≤ A.length)
    (hh : h = (Holes m q A).length) (ha : a = (Xlist q A).length)
    (hcon : 5 * h ≤ 2 * q - 3)
    (hw : 2 ≤ (LargeList q h A).length) : False := by
  obtain ⟨h5, s, hsq, hssum, hs2h, hsmax⟩ :=
    setup_s hm hc hr hq hA hAbounds hsafe hcard hh ha hcon
  obtain ⟨p, hp⟩ : ∃ p, p = (SmallList q h A).length := ⟨_, rfl⟩
  obtain ⟨w, hw'⟩ : ∃ w, w = (LargeList q h A).length := ⟨_, rfl⟩
  have hsplit : p + w = a := by
    have := small_add_large_length q h A
    omega
  -- Small subset sums: at least p+1 of them.
  obtain ⟨Ssmall, hSsmallnodup, hSsmalllen, hSsmallmem⟩ :=
    small_subset_sums_count (q := q) (h := h) hA
  rw [← hp] at hSsmalllen
  have hpp : 2 * p ≤ p * (p + 1) := by
    cases p with
    | zero => decide
    | succ k =>
      have := Nat.mul_le_mul_left (k + 1) (show 2 ≤ k + 1 + 1 by omega)
      omega
  have hSge : p + 1 ≤ Ssmall.length := by omega
  -- Least large entry; every other large entry is ≥ q-h+1 (strict +1).
  have hLne : LargeList q h A ≠ [] := by
    intro hnil
    rw [hnil] at hw
    simp at hw
  obtain ⟨lmin, hlmin, hlminmin⟩ := exists_min_mem_nat hLne
  have hlarge_ge : ∀ l ∈ (LargeList q h A).erase lmin, q - h + 1 ≤ l := by
    intro l hl
    have hlL : l ∈ LargeList q h A := ((mem_erase_iff (large_nodup hA)).mp hl).2
    have hlne : l ≠ lmin := ((mem_erase_iff (large_nodup hA)).mp hl).1
    have hllt : lmin < l := by
      have hle := hlminmin l hlL
      omega
    have hlminh : h < lmin := (mem_largeList.mp hlmin).2
    have hlh : h < l := (mem_largeList.mp hlL).2
    have hpair : SubsetSum (Xlist q A) (lmin + l) := by
      refine ⟨[lmin, l], by simp [hlne.symm], ?_, by simp⟩
      intro x hx
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl
      · exact (mem_largeList.mp hlmin).1
      · exact (mem_largeList.mp hlL).1
    rcases dichotomy_X hm hc hr hq hsafe hh hcon (lmin + l) hpair
        (by have h1 := (mem_xlist_bounds (mem_largeList.mp hlmin).1).2
            have h2 := (mem_xlist_bounds (mem_largeList.mp hlL).1).2
            omega) with h1 | h1
    · omega
    · omega
  -- B = {l + t : l large, l ≠ lmin, t ∈ Σ(small)} via sumset bound.
  obtain ⟨Blist, hBnodup, hBlen, hBmem⟩ := sumset_count
    (nodup_erase (large_nodup hA) lmin) hSsmallnodup
    (by
      intro hnil
      have hlen : ((LargeList q h A).erase lmin).length = w - 1 := by
        rw [List.length_erase_of_mem hlmin]
        omega
      rw [hnil] at hlen
      simp at hlen
      omega)
    (by
      intro hnil
      rw [hnil] at hSge
      simp at hSge)
  have hBge : a ≤ Blist.length + 1 := by
    have hUlen : ((LargeList q h A).erase lmin).length = w - 1 := by
      rw [List.length_erase_of_mem hlmin]
      omega
    omega
  -- Every b ∈ Blist: subset sum of X in [q-h+1, 2h], hence ≤ s.
  have hBprops : ∀ b ∈ Blist, SubsetSum (Xlist q A) b ∧
      q - h + 1 ≤ b ∧ b ≤ 2 * h ∧ b ≤ s := by
    intro b hb
    obtain ⟨l, hl, t, ht, rfl⟩ := hBmem b hb
    have hlL : l ∈ LargeList q h A := ((mem_erase_iff (large_nodup hA)).mp hl).2
    have hlge := hlarge_ge l hl
    have htsum := hSsmallmem t ht
    have hsubsum := subsetSum_large_add_small hlL htsum
    obtain ⟨Tb, hTbnodup, hTbsub, hTbsum⟩ := htsum
    have hle2h : l + t ≤ 2 * h := by
      have := large_add_small_le hm hc hr hq hA hsafe hh hcon
        (mem_largeList.mp hlL).1 (mem_largeList.mp hlL).2 hTbnodup hTbsub
      omega
    exact ⟨hsubsum, by omega, hle2h, hsmax _ hsubsum hle2h⟩
  -- |B| ≤ s - (q-h+1) + 1, so a ≤ 3h-q+1 and s ≥ q-h+a-1.
  have hBinterval := length_add_le_of_mem_interval hBnodup (by
      obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil Blist (by
        intro hnil; rw [hnil] at hBge; simp at hBge; omega)
      have := (hBprops b hb).2.1
      have := (hBprops b hb).2.2.2
      omega)
    (fun b hb => ⟨(hBprops b hb).2.1, (hBprops b hb).2.2.2⟩)
  have ha_le : a + q ≤ 3 * h + 1 := by omega
  have hs_ge : q + a ≤ s + h + 1 := by omega
  -- Equation (2) at s: |Y(s)| ≥ 2.
  have heq2 := eq2 hm hc hr hq hA hAbounds hsafe hcard hh ha hcon hsq hssum
  have hYlen : 2 ≤ (Ylist q r s A).length := by
    have h1 := heq2.1
    omega
  -- Equation (4) with this Blist (window: 4h ≤ q+b from b ≥ q-h+1).
  have heq4 := eq4_ylist hm hc hr hq hA hAbounds hsafe hcard hh ha hcon
    hsq hs2h hssum hYlen hBnodup (by omega)
    (fun b hb => ⟨(hBprops b hb).1, by have := (hBprops b hb).2.1; omega,
      (hBprops b hb).2.2.1⟩)
  have h1 := heq2.1
  omega

/-! ## Case w = 1 (corrected proof §6, enlarged B) -/

theorem w_eq_one_false {m q r c h a : Nat} {A : List Nat}
    (hm : m + r = 3 * q) (hc : c + r = 2 * q) (hr : r ≤ 2) (hq : 15 ≤ q)
    (hA : A.Nodup) (hAbounds : ∀ x ∈ A, 1 ≤ x ∧ x ≤ m)
    (hsafe : Safe m A) (hcard : q + 2 ≤ A.length)
    (hh : h = (Holes m q A).length) (ha : a = (Xlist q A).length)
    (hcon : 5 * h ≤ 2 * q - 3)
    (hw : (LargeList q h A).length = 1) : False := by
  obtain ⟨h5, s, hsq, hssum, hs2h, hsmax⟩ :=
    setup_s hm hc hr hq hA hAbounds hsafe hcard hh ha hcon
  obtain ⟨p, hp⟩ : ∃ p, p = (SmallList q h A).length := ⟨_, rfl⟩
  have hsplit : p + 1 = a := by
    have := small_add_large_length q h A
    omega
  obtain ⟨x, hxL⟩ := List.length_eq_one.mp hw
  have hxmem : x ∈ LargeList q h A := by rw [hxL]; simp
  have hxX : x ∈ Xlist q A := (mem_largeList.mp hxmem).1
  have hxh : h < x := (mem_largeList.mp hxmem).2
  have hxq : x ≤ q := (mem_xlist_bounds hxX).2
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (SmallList q h A).sum := ⟨_, rfl⟩
  have hxσ : x + σ ≤ 2 * h := by
    have := large_add_small_le hm hc hr hq hA hsafe hh hcon hxX hxh
      (small_nodup hA) (fun y hy => hy)
    omega
  have hσself : SubsetSum (SmallList q h A) σ := by
    rw [hσ]
    exact subsetSum_self (small_nodup hA)
  have hσsum : SubsetSum (Xlist q A) σ :=
    subsetSum_mono (fun y hy => (mem_smallList.mp hy).1) hσself
  -- Equation (2) at σ: right side vanishes (σ ≤ h-1), so ceil(σ/2) ≤ p.
  have heq2σ := eq2 hm hc hr hq hA hAbounds hsafe hcard hh ha hcon
    (z := σ) (by omega) hσsum
  have hσle : σ ≤ 2 * p := by
    have h1 := heq2σ.1
    have h2 := heq2σ.2
    omega
  -- Triangular: p(p+1) ≤ 2σ, hence p ≤ 3.
  have htri : p * (p + 1) ≤ 2 * σ := by
    have := sum_ge_triangular p (SmallList q h A) hp.symm (small_nodup hA)
      (fun y hy => (mem_xlist_bounds (mem_smallList.mp hy).1).1)
    omega
  have hp3 : p ≤ 3 := by
    by_cases hgt : 4 ≤ p
    · have hmul : p * 5 ≤ p * (p + 1) :=
        Nat.mul_le_mul_left p (by omega)
      omega
    · omega
  -- s ≥ x + σ (maximality; x+σ is a subset sum ≤ 2h).
  have hs_ge : x + σ ≤ s :=
    hsmax _ (subsetSum_large_add_small hxmem hσself)
      hxσ
  -- Small subset sums list.
  obtain ⟨Ssmall, hSsmallnodup, hSsmalllen, hSsmallmem⟩ :=
    small_subset_sums_count (q := q) (h := h) hA
  rw [← hp] at hSsmalllen
  -- B = {x + t : t ∈ Σ(small)} ∩ window [4h-q, 2h].
  obtain ⟨Blist, hBlist⟩ : ∃ B, B = (Ssmall.map (fun t => x + t)).filter
      (fun b => decide (4 * h ≤ q + b)) := ⟨_, rfl⟩
  have hmapnodup : (Ssmall.map (fun t => x + t)).Nodup :=
    nodup_map_of_inj hSsmallnodup (by
      intro u _ v _ huv
      change x + u = x + v at huv
      omega)
  have hBnodup : Blist.Nodup := by
    rw [hBlist]; exact nodup_filter hmapnodup
  have hBprops : ∀ b ∈ Blist, SubsetSum (Xlist q A) b ∧
      4 * h ≤ q + b ∧ b ≤ 2 * h := by
    intro b hb
    rw [hBlist, List.mem_filter] at hb
    rw [List.mem_map] at hb
    obtain ⟨⟨t, ht, rfl⟩, hwin⟩ := hb
    have htsum := hSsmallmem t ht
    have hsubsum := subsetSum_large_add_small hxmem htsum
    obtain ⟨Tb, hTbnodup, hTbsub, hTbsum⟩ := htsum
    have hle2h : x + t ≤ 2 * h := by
      have := large_add_small_le hm hc hr hq hA hsafe hh hcon hxX hxh
        hTbnodup hTbsub
      omega
    exact ⟨hsubsum, of_decide_eq_true hwin, hle2h⟩
  -- Filter partition: Blist + below = |Ssmall|.
  have hpart := length_filter_pred_add (p := fun b => 4 * h ≤ q + b)
    (Ssmall.map (fun t => x + t))
  rw [← hBlist] at hpart
  obtain ⟨Below, hBelow⟩ : ∃ L, L = (Ssmall.map (fun t => x + t)).filter
      (fun b => decide (¬ 4 * h ≤ q + b)) := ⟨_, rfl⟩
  rw [← hBelow] at hpart
  simp only [List.length_map] at hpart
  have hBelowprops : ∀ b ∈ Below, x ≤ b ∧ ¬ 4 * h ≤ q + b := by
    intro b hb
    rw [hBelow, List.mem_filter] at hb
    rw [List.mem_map] at hb
    obtain ⟨⟨t, -, rfl⟩, hnot⟩ := hb
    exact ⟨by omega, of_decide_eq_true hnot⟩
  have hBelownodup : Below.Nodup := by
    rw [hBelow]; exact nodup_filter hmapnodup
  have heq2s := eq2 hm hc hr hq hA hAbounds hsafe hcard hh ha hcon hsq hssum
  -- Case split p = 0,1,2,3 (table in corrected proof §6).
  have hpcases : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
  rcases hpcases with rfl | rfl | rfl | rfl
  · -- p = 0: x ≥ 2h by (3), |Y| ≥ h, |B| ≥ 1.
    have hxbound : 2 * h ≤ x := by
      have h3 := eq3 hm hc hr hq hA hAbounds hsafe hcard hh ha hcon hxq
        (subsetSum_singleton_of_mem hxX) (by omega)
      have := h3.2
      omega
    have hBelow0 : Below.length = 0 := by
      by_cases hne : Below = []
      · rw [hne]; simp
      · obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil Below hne
        have hb' := hBelowprops b hb
        omega
    have hYlen : 2 ≤ (Ylist q r s A).length := by
      have h1 := heq2s.1
      omega
    have heq4 := eq4_ylist hm hc hr hq hA hAbounds hsafe hcard hh ha hcon
      hsq hs2h hssum hYlen hBnodup (by omega) hBprops
    have h1 := heq2s.1
    omega
  · -- p = 1: x ≥ 2h-2, s ≥ 2h-1, |Y| ≥ h-1, |B| ≥ 2.
    have hxbound : 2 * h ≤ x + 2 := by
      have h3 := eq3 hm hc hr hq hA hAbounds hsafe hcard hh ha hcon hxq
        (subsetSum_singleton_of_mem hxX) (by omega)
      have := h3.2
      omega
    have hBelow0 : Below.length = 0 := by
      by_cases hne : Below = []
      · rw [hne]; simp
      · obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil Below hne
        have hb' := hBelowprops b hb
        omega
    have hYlen : 2 ≤ (Ylist q r s A).length := by
      have h1 := heq2s.1
      omega
    have heq4 := eq4_ylist hm hc hr hq hA hAbounds hsafe hcard hh ha hcon
      hsq hs2h hssum hYlen hBnodup (by omega) hBprops
    have h1 := heq2s.1
    omega
  · -- p = 2: x ≥ 2h-4, s ≥ 2h-1, |Y| ≥ h-2, |B| ≥ 4.
    have hxbound : 2 * h ≤ x + 4 := by
      have h3 := eq3 hm hc hr hq hA hAbounds hsafe hcard hh ha hcon hxq
        (subsetSum_singleton_of_mem hxX) (by omega)
      have := h3.2
      omega
    have hBelow0 : Below.length = 0 := by
      by_cases hne : Below = []
      · rw [hne]; simp
      · obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil Below hne
        have hb' := hBelowprops b hb
        omega
    have hYlen : 2 ≤ (Ylist q r s A).length := by
      have h1 := heq2s.1
      omega
    have heq4 := eq4_ylist hm hc hr hq hA hAbounds hsafe hcard hh ha hcon
      hsq hs2h hssum hYlen hBnodup (by omega) hBprops
    have h1 := heq2s.1
    omega
  · -- p = 3: x ≥ 2h-6, s ≥ 2h, |Y| ≥ h-3, |B| ≥ 6 (at most one below).
    -- Edge: eq3 needs 6 < x. If x ≤ 6 then h = 5, x = 6, σ ≥ 6,
    -- contradicting x + σ ≤ 2h. (Corrected proof §6 asserts x > 2p
    -- from x > h ≥ 5, which fails at p = 3, h = 5, x = 6; that
    -- subcase is impossible by the triangular bound, repaired here.)
    have hxbound : 2 * h ≤ x + 6 := by
      by_cases hx6 : 6 < x
      · have h3 := eq3 hm hc hr hq hA hAbounds hsafe hcard hh ha hcon hxq
          (subsetSum_singleton_of_mem hxX) (by omega)
        have := h3.2
        omega
      · omega
    have hBelow1 : Below.length ≤ 1 := by
      have hsub : ∀ b ∈ Below, b ∈ [x] := by
        intro b hb
        have hb' := hBelowprops b hb
        simp only [List.mem_singleton]
        omega
      have := length_le_of_nodup_subset hBelownodup hsub
      simpa using this
    have hYlen : 2 ≤ (Ylist q r s A).length := by
      have h1 := heq2s.1
      omega
    have heq4 := eq4_ylist hm hc hr hq hA hAbounds hsafe hcard hh ha hcon
      hsq hs2h hssum hYlen hBnodup (by omega) hBprops
    have h1 := heq2s.1
    omega

end Erdos361W

#print axioms Erdos361W.exists_greatest_subset_sum_le
#print axioms Erdos361W.setup_s
#print axioms Erdos361W.w_ge_two_false
#print axioms Erdos361W.w_eq_one_false
