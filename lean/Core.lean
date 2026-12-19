/-!
# Erdős #361 — Lean core formalization (Agent 5, swarm 2026-12-18)

Attribution: this project is a respectful continuation of existing Erdős #361
research. Cinna Davis's eventual exact formula and Section 4 restricted-sum
argument, Zhuang–Li–Cai–Yang §15 Question 3, Alon (1987), and Matijasevick
are prior work to be credited; nothing here claims novelty, priority, or a
strongest known result, and nothing implies collaboration or endorsement.
AI assistance is disclosed: this file was produced with AI assistance and
checked by the Lean kernel (build log alongside).

STATUS: this file formalizes Lemma 1 (central interval) and equation (2)
(including the r=2, z=0 endpoint edge) of the corrected q ≥ 23 proof.
It does NOT prove the main omission-bound theorem. No `sorry`/`admit`/
custom axioms in proved material; see `#print axioms` at the end.
Lean 4 core only (no Mathlib), so finite-set cardinality is done with
nodup lists.
-/

namespace Erdos361Core

/-! ## Generic nodup-list cardinality lemmas (Mathlib-free) -/

/-- A nodup list contained in another list is no longer. -/
theorem length_le_of_nodup_subset {α : Type} [DecidableEq α]
    {l m : List α} (hl : l.Nodup) (hsub : ∀ x ∈ l, x ∈ m) :
    l.length ≤ m.length := by
  induction l generalizing m with
  | nil => simp
  | cons a t ih =>
    have ha : a ∈ m := hsub a (by simp)
    have hnodup := List.nodup_cons.mp hl
    have hsub' : ∀ x ∈ t, x ∈ m.erase a := by
      intro x hx
      have hxa : x ≠ a := fun h => hnodup.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hxa).mpr (hsub x (by simp [hx]))
    have := ih hnodup.2 hsub'
    have hlen : (m.erase a).length = m.length - 1 :=
      List.length_erase_of_mem ha
    have hm : 0 < m.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

/-- Injective map on a nodup list stays nodup. -/
theorem nodup_map_of_inj {α β : Type} {f : α → β} {l : List α}
    (hl : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hnodup := List.nodup_cons.mp hl
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro hmem
      simp only [List.mem_map] at hmem
      obtain ⟨x, hx, hfx⟩ := hmem
      have : a = x := hinj a (by simp) x (by simp [hx]) hfx.symm
      exact hnodup.1 (this ▸ hx)
    · exact ih hnodup.2 (fun x hx y hy h => hinj x (by simp [hx]) y (by simp [hy]) h)

/-- Filtering preserves nodup. -/
theorem nodup_filter {α : Type} {p : α → Bool} {l : List α}
    (hl : l.Nodup) : (l.filter p).Nodup :=
  hl.filter p

/-- Length split by a decidable predicate (Bool form). -/
theorem length_filter_add {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases hp : p a = true <;> simp [List.filter_cons, hp] <;> omega

/-- A nodup list of integers inside `[a, b]` has length at most `b - a + 1`. -/
theorem length_le_interval {l : List Int} {a b : Int}
    (hab : a ≤ b + 1)
    (hl : l.Nodup) (hsub : ∀ x ∈ l, a ≤ x ∧ x ≤ b) :
    (l.length : Int) ≤ b - a + 1 := by
  by_cases hab : a ≤ b
  · -- map x ↦ (x - a).toNat into range (b - a + 1).toNat
    have hmap : ((l.map (fun x => (x - a).toNat)).length) ≤
        (List.range (b - a + 1).toNat).length := by
      apply length_le_of_nodup_subset
      · apply nodup_map_of_inj hl
        intro x hx y hy hxy
        have hx' := hsub x hx
        have hy' := hsub y hy
        simp only at hxy
        omega
      · intro y hy
        simp only [List.mem_map] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        have hx' := hsub x hx
        simp only [List.mem_range]
        omega
    simp only [List.length_map, List.length_range] at hmap
    omega
  · -- interval empty, so l is empty
    have : l = [] := by
      match l with
      | [] => rfl
      | x :: t =>
        have := hsub x (by simp)
        omega
    simp [this]
    omega

/-- Two disjoint nodup integer lists inside `[a, b]` together fit. -/
theorem length_add_le_interval {l₁ l₂ : List Int} {a b : Int}
    (hab : a ≤ b + 1)
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (hdisj : ∀ x ∈ l₁, x ∉ l₂)
    (hsub₁ : ∀ x ∈ l₁, a ≤ x ∧ x ≤ b)
    (hsub₂ : ∀ x ∈ l₂, a ≤ x ∧ x ≤ b) :
    (l₁.length : Int) + l₂.length ≤ b - a + 1 := by
  have happ : (l₁ ++ l₂).Nodup := by
    show List.Pairwise (· ≠ ·) (l₁ ++ l₂)
    rw [List.pairwise_append]
    refine ⟨h₁, h₂, ?_⟩
    intro x hx y hy hcon
    exact hdisj x hx (hcon ▸ hy)
  have := length_le_interval hab happ (a := a) (b := b) (by
    intro x hx
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · exact hsub₁ x hx
    · exact hsub₂ x hx)
  simp only [List.length_append] at this
  omega

/-- A nonempty list of integers has a least element (in the list). -/
theorem exists_min_mem {l : List Int} (hl : l ≠ []) :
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


/-! ## Lemma 1, shifted form -/

/-- No three distinct elements sum to `r`. -/
def TripleFree (S : List Int) (r : Int) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → x + y + z ≠ r

/-- The P/N counting heart of Lemma 1 (corrected proof §1), abstracted.
`P ⊆ [1,u]`, `N ⊆ [1,u-1+r]`, `r ∈ {0,1}`, forbidden mixed sums.
Conclusion `|P| + |N| ≤ u + 1` via the two translation arguments. -/
theorem lemma1_PN {P N : List Int} {u r : Int}
    (hu : 0 < u) (hr : r = 0 ∨ r = 1)
    (hPnodup : P.Nodup) (hNnodup : N.Nodup)
    (hP : ∀ p ∈ P, 1 ≤ p ∧ p ≤ u)
    (hN : ∀ n ∈ N, 1 ≤ n ∧ n ≤ u - 1 + r)
    (hf1 : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → p + p' ∉ N)
    (hf2 : ∀ n ∈ N, ∀ n' ∈ N, n ≠ n' → n + n' - r ∉ P) :
    (P.length : Int) + N.length ≤ u + 1 := by
  have hr01 : 0 ≤ r ∧ r ≤ 1 := by rcases hr with rfl | rfl <;> omega
  by_cases hPempty : P = []
  · subst hPempty
    simp only [List.length_nil]
    have h := length_le_interval (l := N) (a := 1) (b := u - 1 + r)
      (by omega) hNnodup hN
    omega
  by_cases hNempty : N = []
  · subst hNempty
    simp only [List.length_nil]
    have h := length_le_interval (l := P) (a := 1) (b := u)
      (by omega) hPnodup hP
    omega
  obtain ⟨α, hαP, hαmin⟩ := exists_min_mem hPempty
  obtain ⟨β, hβN, hβmin⟩ := exists_min_mem hNempty
  have hα := hP α hαP
  have hβ := hN β hβN
  by_cases hcase : β > α
  · -- Translate P \ {α} by +α; disjoint from N.
    obtain ⟨T, hT⟩ : ∃ T, T = (P.erase α).map (· + α) := ⟨_, rfl⟩
    have hTnodup : T.Nodup := by
      rw [hT]
      apply nodup_map_of_inj (hPnodup.erase α)
      intro x _ y _ hxy; omega
    have hTlen : (T.length : Int) = P.length - 1 := by
      rw [hT, List.length_map, List.length_erase_of_mem hαP]
      have hpos : 0 < P.length := List.length_pos_of_mem hαP
      omega
    have hTmem : ∀ t ∈ T, ∃ p ∈ P, p ≠ α ∧ t = p + α := by
      intro t ht
      rw [hT, List.mem_map] at ht
      obtain ⟨p, hp, rfl⟩ := ht
      exact ⟨p, (hPnodup.mem_erase_iff.mp hp).2,
        (hPnodup.mem_erase_iff.mp hp).1, rfl⟩
    have hdisj : ∀ t ∈ T, t ∉ N := by
      intro t ht htN
      obtain ⟨p, hpP, hpα, rfl⟩ := hTmem t ht
      exact hf1 α hαP p hpP (fun h => hpα h.symm) (by
          have heq : α + p = p + α := by omega
          exact heq ▸ htN)
    have hsplit := length_filter_add (fun t => decide (t ≤ u - 1 + r)) T
    obtain ⟨T₁, hT₁⟩ : ∃ T₁, T₁ = T.filter (fun t => decide (t ≤ u - 1 + r)) :=
      ⟨_, rfl⟩
    obtain ⟨T₂, hT₂⟩ : ∃ T₂, T₂ = T.filter (fun t => !decide (t ≤ u - 1 + r)) :=
      ⟨_, rfl⟩
    have hT₁mem : ∀ t ∈ T₁, t ∈ T ∧ t ≤ u - 1 + r := by
      intro t ht
      rw [hT₁, List.mem_filter] at ht
      exact ⟨ht.1, of_decide_eq_true ht.2⟩
    have hT₂mem : ∀ t ∈ T₂, t ∈ T ∧ t > u - 1 + r := by
      intro t ht
      rw [hT₂, List.mem_filter] at ht
      refine ⟨ht.1, ?_⟩
      have hnot : ¬ (t ≤ u - 1 + r) := fun h => by
        rw [decide_eq_true h] at ht
        exact absurd ht.2 (by decide)
      omega
    have hT₁nodup : T₁.Nodup := by rw [hT₁]; exact nodup_filter hTnodup
    have hT₂nodup : T₂.Nodup := by rw [hT₂]; exact nodup_filter hTnodup
    have hcount₁ : (T₁.length : Int) + N.length ≤ u - 1 + r - α := by
      have h := length_add_le_interval (l₁ := T₁) (l₂ := N)
        (a := α + 1) (b := u - 1 + r) (by omega)
        hT₁nodup hNnodup
        (fun t ht => hdisj t (hT₁mem t ht).1)
        (by
          intro t ht
          obtain ⟨htT, htub⟩ := hT₁mem t ht
          obtain ⟨p, hpP, hpα, rfl⟩ := hTmem t htT
          have hp := hP p hpP
          have hpmin := hαmin p hpP
          constructor <;> omega)
        (by
          intro n hn
          have hn' := hN n hn
          have hnmin := hβmin n hn
          constructor <;> omega)
      omega
    have hcount₂ : (T₂.length : Int) ≤ α - r + 1 := by
      have hmaplen : ((T₂.map (· - α)).length : Int) = T₂.length := by simp
      have h := length_le_interval (l := T₂.map (· - α))
        (a := u + r - α) (b := u) (by omega)
        (nodup_map_of_inj hT₂nodup (fun x _ y _ hxy => by omega))
        (by
          intro y hy
          rw [List.mem_map] at hy
          obtain ⟨t, ht, rfl⟩ := hy
          obtain ⟨htT, htlb⟩ := hT₂mem t ht
          obtain ⟨p, hpP, -, rfl⟩ := hTmem t htT
          have hp := hP p hpP
          constructor <;> omega)
      omega
    rw [← hT₁, ← hT₂] at hsplit
    omega
  · -- β ≤ α: translate N \ {β} by +(β - r); disjoint from P.
    obtain ⟨T, hT⟩ : ∃ T, T = (N.erase β).map (· + (β - r)) := ⟨_, rfl⟩
    have hTnodup : T.Nodup := by
      rw [hT]
      apply nodup_map_of_inj (hNnodup.erase β)
      intro x _ y _ hxy; omega
    have hTlen : (T.length : Int) = N.length - 1 := by
      rw [hT, List.length_map, List.length_erase_of_mem hβN]
      have hpos : 0 < N.length := List.length_pos_of_mem hβN
      omega
    have hTmem : ∀ t ∈ T, ∃ n ∈ N, n ≠ β ∧ t = n + (β - r) := by
      intro t ht
      rw [hT, List.mem_map] at ht
      obtain ⟨n, hn, rfl⟩ := ht
      exact ⟨n, (hNnodup.mem_erase_iff.mp hn).2,
        (hNnodup.mem_erase_iff.mp hn).1, rfl⟩
    have hdisj : ∀ t ∈ T, t ∉ P := by
      intro t ht htP
      obtain ⟨n, hnN, hnβ, rfl⟩ := hTmem t ht
      exact hf2 n hnN β hβN hnβ (by
        have heq : n + (β - r) = n + β - r := by omega
        rw [heq] at htP; exact htP)
    have hsplit := length_filter_add (fun t => decide (t ≤ u)) T
    obtain ⟨T₁, hT₁⟩ : ∃ T₁, T₁ = T.filter (fun t => decide (t ≤ u)) := ⟨_, rfl⟩
    obtain ⟨T₂, hT₂⟩ : ∃ T₂, T₂ = T.filter (fun t => !decide (t ≤ u)) := ⟨_, rfl⟩
    have hT₁mem : ∀ t ∈ T₁, t ∈ T ∧ t ≤ u := by
      intro t ht
      rw [hT₁, List.mem_filter] at ht
      exact ⟨ht.1, of_decide_eq_true ht.2⟩
    have hT₂mem : ∀ t ∈ T₂, t ∈ T ∧ t > u := by
      intro t ht
      rw [hT₂, List.mem_filter] at ht
      refine ⟨ht.1, ?_⟩
      have hnot : ¬ (t ≤ u) := fun h => by
        rw [decide_eq_true h] at ht
        exact absurd ht.2 (by decide)
      omega
    have hT₁nodup : T₁.Nodup := by rw [hT₁]; exact nodup_filter hTnodup
    have hT₂nodup : T₂.Nodup := by rw [hT₂]; exact nodup_filter hTnodup
    have hcount₁ : (T₁.length : Int) + P.length ≤ u - β + 1 := by
      have h := length_add_le_interval (l₁ := T₁) (l₂ := P)
        (a := β) (b := u) (by omega)
        hT₁nodup hPnodup
        (fun t ht => hdisj t (hT₁mem t ht).1)
        (by
          intro t ht
          obtain ⟨htT, htub⟩ := hT₁mem t ht
          obtain ⟨n, hnN, hnβ, rfl⟩ := hTmem t htT
          have hn := hN n hnN
          have hnmin := hβmin n hnN
          constructor <;> omega)
        (by
          intro p hp
          have hp' := hP p hp
          have hpmin := hαmin p hp
          constructor <;> omega)
      omega
    have hcount₂ : (T₂.length : Int) ≤ β - 1 := by
      have hmaplen : ((T₂.map (· - (β - r))).length : Int) = T₂.length := by simp
      have h := length_le_interval (l := T₂.map (· - (β - r)))
        (a := u + r - β + 1) (b := u - 1 + r) (by omega)
        (nodup_map_of_inj hT₂nodup (fun x _ y _ hxy => by omega))
        (by
          intro y hy
          rw [List.mem_map] at hy
          obtain ⟨t, ht, rfl⟩ := hy
          obtain ⟨htT, htlb⟩ := hT₂mem t ht
          obtain ⟨n, hnN, -, rfl⟩ := hTmem t htT
          have hn := hN n hnN
          constructor <;> omega)
      omega
    rw [← hT₁, ← hT₂] at hsplit
    omega

/-- Length split by a decidable proposition. -/
theorem length_filter_pred_add {α : Type} {p : α → Prop} [DecidablePred p]
    (l : List α) :
    (l.filter (fun x => decide (p x))).length +
      (l.filter (fun x => decide (¬ p x))).length = l.length := by
  have hcong : ∀ l : List α,
      l.filter (fun x => decide (¬ p x)) =
        l.filter (fun x => !decide (p x)) := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      by_cases hp : p a <;> simp [List.filter_cons, hp, ih]
  rw [hcong]
  exact length_filter_add (fun x => decide (p x)) l

/-- Lemma 1 shifted, `r ∈ {0,1}`: a triple-free (sum `r`) nodup subset of
`[1-u, u]` has at most `u+1` elements. Includes the `r=0, 0∈S` case. -/
theorem lemma1_shifted_le1 {S : List Int} {u r : Int}
    (hu : 0 < u) (hr : r = 0 ∨ r = 1) (hS : S.Nodup)
    (hb : ∀ x ∈ S, 1 - u ≤ x ∧ x ≤ u) (htf : TripleFree S r) :
    (S.length : Int) ≤ u + 1 := by
  obtain ⟨P, hPdef⟩ : ∃ P, P = S.filter (fun x => decide (0 < x)) := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = S.filter (fun x => decide (¬ 0 < x)) := ⟨_, rfl⟩
  have hPmem : ∀ p ∈ P, p ∈ S ∧ 0 < p := by
    intro p hp
    rw [hPdef, List.mem_filter] at hp
    exact ⟨hp.1, of_decide_eq_true hp.2⟩
  have hQmem : ∀ x ∈ Q, x ∈ S ∧ x ≤ 0 := by
    intro x hx
    rw [hQdef, List.mem_filter] at hx
    have hnot : ¬ 0 < x := of_decide_eq_true hx.2
    exact ⟨hx.1, by omega⟩
  have hPQlen : P.length + Q.length = S.length := by
    rw [hPdef, hQdef]
    exact length_filter_pred_add S
  have hPnodup : P.Nodup := by rw [hPdef]; exact nodup_filter hS
  have hQnodup : Q.Nodup := by rw [hQdef]; exact nodup_filter hS
  have hPbounds : ∀ p ∈ P, 1 ≤ p ∧ p ≤ u := by
    intro p hp
    have h1 := hPmem p hp
    have h2 := hb p h1.1
    constructor <;> omega
  by_cases h0 : r = 0 ∧ 0 ∈ S
  · -- Special case r = 0, 0 ∈ S: N = { -x : x ∈ Q, x ≠ 0 }.
    obtain ⟨rfl, h0S⟩ := h0
    obtain ⟨N, hNdef⟩ : ∃ N, N = (Q.erase 0).map (fun x => -x) := ⟨_, rfl⟩
    have h0Q : 0 ∈ Q := by
      rw [hQdef, List.mem_filter]
      exact ⟨h0S, by decide⟩
    have hNlen : (N.length : Int) = Q.length - 1 := by
      rw [hNdef, List.length_map, List.length_erase_of_mem h0Q]
      have hpos : 0 < Q.length := List.length_pos_of_mem h0Q
      omega
    have hNnodup : N.Nodup := by
      rw [hNdef]
      apply nodup_map_of_inj (hQnodup.erase 0)
      intro x _ y _ hxy; omega
    have hNmem : ∀ n ∈ N, ∃ x ∈ S, x < 0 ∧ n = -x := by
      intro n hn
      rw [hNdef, List.mem_map] at hn
      obtain ⟨x, hx, rfl⟩ := hn
      have hxQ : x ∈ Q := List.mem_of_mem_erase hx
      have hx0 : x ≠ 0 := by
        intro h
        subst h
        exact hQnodup.not_mem_erase hx
      have h1 := hQmem x hxQ
      exact ⟨x, h1.1, by omega, rfl⟩
    have hNbounds : ∀ n ∈ N, 1 ≤ n ∧ n ≤ u - 1 := by
      intro n hn
      obtain ⟨x, hxS, hxneg, rfl⟩ := hNmem n hn
      have h2 := hb x hxS
      constructor <;> omega
    have hdisj : ∀ p ∈ P, p ∉ N := by
      intro p hp hpN
      obtain ⟨x, hxS, hxneg, hpx⟩ := hNmem p hpN
      have h1 := hPmem p hp
      exact htf x hxS p h1.1 0 h0S (by omega) (by omega) (by omega) (by omega)
    have hsplit := length_filter_add (fun p => decide (p ≤ u - 1)) P
    obtain ⟨P₁, hP₁⟩ : ∃ P₁, P₁ = P.filter (fun p => decide (p ≤ u - 1)) :=
      ⟨_, rfl⟩
    obtain ⟨P₂, hP₂⟩ : ∃ P₂, P₂ = P.filter (fun p => !decide (p ≤ u - 1)) :=
      ⟨_, rfl⟩
    have hP₁mem : ∀ p ∈ P₁, p ∈ P ∧ p ≤ u - 1 := by
      intro p hp
      rw [hP₁, List.mem_filter] at hp
      exact ⟨hp.1, of_decide_eq_true hp.2⟩
    have hP₂mem : ∀ p ∈ P₂, p ∈ P ∧ p > u - 1 := by
      intro p hp
      rw [hP₂, List.mem_filter] at hp
      refine ⟨hp.1, ?_⟩
      have hnot : ¬ (p ≤ u - 1) := fun h => by
        rw [decide_eq_true h] at hp
        exact absurd hp.2 (by decide)
      omega
    have hcount₁ : (P₁.length : Int) + N.length ≤ u - 1 := by
      have h := length_add_le_interval (l₁ := P₁) (l₂ := N)
        (a := 1) (b := u - 1) (by omega)
        (by rw [hP₁]; exact nodup_filter hPnodup) hNnodup
        (fun p hp => hdisj p (hP₁mem p hp).1)
        (by
          intro p hp
          have h1 := hPbounds p (hP₁mem p hp).1
          have h2 := (hP₁mem p hp).2
          constructor <;> omega)
        hNbounds
      omega
    have hcount₂ : (P₂.length : Int) ≤ 1 := by
      have h := length_le_interval (l := P₂) (a := u) (b := u) (by omega)
        (by rw [hP₂]; exact nodup_filter hPnodup)
        (by
          intro p hp
          have h1 := hPbounds p (hP₂mem p hp).1
          have h2 := (hP₂mem p hp).2
          constructor <;> omega)
      omega
    rw [← hP₁, ← hP₂] at hsplit
    omega
  · -- General case: N = { r - x : x ∈ Q }.
    obtain ⟨N, hNdef⟩ : ∃ N, N = Q.map (fun x => r - x) := ⟨_, rfl⟩
    have hNlen : N.length = Q.length := by rw [hNdef, List.length_map]
    have hNnodup : N.Nodup := by
      rw [hNdef]
      apply nodup_map_of_inj (by rw [hQdef]; exact nodup_filter hS)
      intro x _ y _ hxy; omega
    have hNmem : ∀ n ∈ N, ∃ x ∈ S, x ≤ 0 ∧ n = r - x := by
      intro n hn
      rw [hNdef, List.mem_map] at hn
      obtain ⟨x, hx, rfl⟩ := hn
      have h1 := hQmem x hx
      exact ⟨x, h1.1, h1.2, rfl⟩
    have hNbounds : ∀ n ∈ N, 1 ≤ n ∧ n ≤ u - 1 + r := by
      intro n hn
      obtain ⟨x, hxS, hxle, rfl⟩ := hNmem n hn
      have h2 := hb x hxS
      constructor
      · rcases hr with rfl | rfl
        · have hx0 : x ≠ 0 := fun h => h0 ⟨rfl, h ▸ hxS⟩
          omega
        · omega
      · omega
    have hf1 : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → p + p' ∉ N := by
      intro p hp p' hp' hpp' hmem
      obtain ⟨x, hxS, hxle, hxeq⟩ := hNmem (p + p') hmem
      have h1 := hPmem p hp
      have h2 := hPmem p' hp'
      exact htf x hxS p h1.1 p' h2.1 (by omega) (by omega) hpp' (by omega)
    have hf2 : ∀ n ∈ N, ∀ n' ∈ N, n ≠ n' → n + n' - r ∉ P := by
      intro n hn n' hn' hnn' hmem
      obtain ⟨x, hxS, hxle, rfl⟩ := hNmem n hn
      obtain ⟨x', hx'S, hx'le, rfl⟩ := hNmem n' hn'
      have hxx' : x ≠ x' := fun h => hnn' (by rw [h])
      have h1 := hPmem (r - x + (r - x') - r) hmem
      exact htf x hxS x' hx'S (r - x + (r - x') - r) h1.1
        hxx' (by omega) (by omega) (by omega)
    have h := lemma1_PN hu hr hPnodup hNnodup hPbounds hNbounds hf1 hf2
    omega

/-- Lemma 1 shifted, `r ∈ {0,1,2}` (r = 2 by reflection `x ↦ 1 - x`). -/
theorem lemma1_shifted {S : List Int} {u r : Int}
    (hu : 0 < u) (hr : r = 0 ∨ r = 1 ∨ r = 2) (hS : S.Nodup)
    (hb : ∀ x ∈ S, 1 - u ≤ x ∧ x ≤ u) (htf : TripleFree S r) :
    (S.length : Int) ≤ u + 1 := by
  rcases hr with rfl | rfl | rfl
  · exact lemma1_shifted_le1 hu (Or.inl rfl) hS hb htf
  · exact lemma1_shifted_le1 hu (Or.inr rfl) hS hb htf
  · obtain ⟨S', hS'⟩ : ∃ S', S' = S.map (fun x => 1 - x) := ⟨_, rfl⟩
    have hlen : S'.length = S.length := by rw [hS', List.length_map]
    have h := lemma1_shifted_le1 (S := S') (r := 1) hu (Or.inr rfl)
      (by
        rw [hS']
        apply nodup_map_of_inj hS
        intro x _ y _ hxy; omega)
      (by
        intro y hy
        rw [hS', List.mem_map] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        have h2 := hb x hx
        constructor <;> omega)
      (by
        intro y hy y' hy' y'' hy'' hyy' hyy'' hy'y''
        rw [hS', List.mem_map] at hy hy' hy''
        obtain ⟨x, hx, rfl⟩ := hy
        obtain ⟨x', hx', rfl⟩ := hy'
        obtain ⟨x'', hx'', rfl⟩ := hy''
        intro hsum
        exact htf x hx x' hx' x'' hx''
          (by intro h; apply hyy'; rw [h])
          (by intro h; apply hyy''; rw [h])
          (by intro h; apply hy'y''; rw [h])
          (by omega))
    omega

/-- Safety, as in the audit encoding: no nodup sublist of `A` sums to `2m`. -/
def Safe (m : Nat) (A : List Nat) : Prop :=
  ∀ B : List Nat, B.Nodup → (∀ x ∈ B, x ∈ A) → B.sum ≠ 2 * m

/-- Lemma 1 (central interval), corrected proof §1: a safe set has at most
`u+1` members in `[c-u+1, c+u]`, where `m + r = 3q`, `c + r = 2q`, `r ≤ 2`.
The interval condition is written truncation-free as `c+1 ≤ x+u ∧ x ≤ c+u`. -/
theorem lemma1_central {m q r c u : Nat} {A : List Nat}
    (hm : m + r = 3 * q) (hc : c + r = 2 * q) (hr : r ≤ 2) (hu : 0 < u)
    (hA : A.Nodup) (hsafe : Safe m A) :
    ((A.filter (fun x => decide (c + 1 ≤ x + u ∧ x ≤ c + u))).length : Int)
      ≤ u + 1 := by
  obtain ⟨F, hF⟩ : ∃ F, F = A.filter (fun x => decide (c + 1 ≤ x + u ∧ x ≤ c + u)) :=
    ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = F.map (fun x : Nat => (x : Int) - (c : Int)) := ⟨_, rfl⟩
  have hFmem : ∀ x ∈ F, x ∈ A ∧ c + 1 ≤ x + u ∧ x ≤ c + u := by
    intro x hx
    rw [hF, List.mem_filter] at hx
    exact ⟨hx.1, of_decide_eq_true hx.2⟩
  have hlen : S.length = F.length := by rw [hS, List.length_map]
  have h := lemma1_shifted (S := S) (u := (u : Int)) (r := (r : Int))
    (by omega)
    (by omega)
    (by
      rw [hS]
      apply nodup_map_of_inj (by rw [hF]; exact nodup_filter hA)
      intro x _ y _ hxy
      simp only at hxy
      omega)
    (by
      intro y hy
      rw [hS, List.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have h2 := hFmem x hx
      constructor <;> omega)
    (by
      intro y hy y' hy' y'' hy'' hyy' hyy'' hy'y'' hsum
      rw [hS, List.mem_map] at hy hy' hy''
      obtain ⟨a, ha, rfl⟩ := hy
      obtain ⟨b, hb', rfl⟩ := hy'
      obtain ⟨d, hd, rfl⟩ := hy''
      have haA := (hFmem a ha).1
      have hbA := (hFmem b hb').1
      have hdA := (hFmem d hd).1
      have hab : a ≠ b := by
        intro h; apply hyy'; rw [h]
      have had : a ≠ d := by
        intro h; apply hyy''; rw [h]
      have hbd : b ≠ d := by
        intro h; apply hy'y''; rw [h]
      have hsumNat : a + b + d = 2 * m := by omega
      exact hsafe [a, b, d]
        (by simp [hab, had, hbd])
        (by
          intro x hx
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil,
            or_false] at hx
          rcases hx with rfl | rfl | rfl
          · exact haA
          · exact hbA
          · exact hdA)
        (by simp [List.sum_cons]; omega))
  rw [← hF]
  omega

/-! ## Equation (2) infrastructure: holes, pair forcing, equation (1) -/

/-- Hole indices `d ∈ [0,q]` with `m - d ∉ A`. -/
def Holes (m q : Nat) (A : List Nat) : List Nat :=
  (List.range (q + 1)).filter (fun d => decide (m - d ∉ A))

/-- `X = A ∩ [1,q]`. -/
def Xlist (q : Nat) (A : List Nat) : List Nat :=
  A.filter (fun x => decide (1 ≤ x ∧ x ≤ q))

/-- `E = A ∩ [1,c-1]`, written `x < c` (A's lower bound is a hypothesis
where needed). -/
def Elist (c : Nat) (A : List Nat) : List Nat :=
  A.filter (fun x => decide (x < c))

/-- `Y(z) = A ∩ [q+1, q-r+z+1]`; endpoint written `q+z+1-r` (Nat subtraction
is genuine here since `r ≤ 2 ≤ q+z+1` in applications; the edge cases where
the endpoint is `≤ q` are exactly `(r,z) ∈ {(1,0),(2,0),(2,1)}`, see
`endpoint_le_iff`). -/
def Ylist (q r z : Nat) (A : List Nat) : List Nat :=
  A.filter (fun x => decide (q + 1 ≤ x ∧ x ≤ q + z + 1 - r))

/-- `z` is a subset sum of the list `E` (nodup sublist summing to `z`). -/
def SubsetSum (E : List Nat) (z : Nat) : Prop :=
  ∃ B : List Nat, B.Nodup ∧ (∀ x ∈ B, x ∈ E) ∧ B.sum = z

/-- Endpoint edge characterization for equation (2): the endpoint
`q+z+1-r` is `≤ q` exactly in the cases `(1,0)`, `(2,0)`, `(2,1)`.
In particular `r=2, z=0` gives endpoint `q-1` and `Y(z) = ∅`. -/
theorem endpoint_le_iff {q r z : Nat} (hr : r ≤ 2) :
    q + z + 1 - r ≤ q ↔ (r = 1 ∧ z = 0) ∨ (r = 2 ∧ z ≤ 1) := by
  omega

/-- Pair completion (corrected proof §2 mechanism): a subset of `E` summing
to `z = d + e` with `d ≠ e`, `d,e ≤ q`, plus both `m-d, m-e ∈ A`, would sum
to `2m`. Hence each such pair forces a hole. -/
theorem pair_completion {m q c z d e : Nat} {A B : List Nat}
    (hcq : c + q = m) (hsafe : Safe m A)
    (hBnodup : B.Nodup) (hBsub : ∀ x ∈ B, x ∈ A)
    (hBsmall : ∀ x ∈ B, x < c)
    (hBsum : B.sum = z)
    (hd : d ≤ q) (he : e ≤ q) (hde : d ≠ e) (hsum : d + e = z)
    (hmem1 : m - d ∈ A) (hmem2 : m - e ∈ A) : False := by
  have h1 : c ≤ m - d := by omega
  have h2 : c ≤ m - e := by omega
  have hnotin1 : m - d ∉ B := fun hx => by have hlt := hBsmall _ hx; omega
  have hnotin2 : m - e ∉ B := fun hx => by have hlt := hBsmall _ hx; omega
  have hne : m - d ≠ m - e := by
    intro hcon; apply hde; omega
  apply hsafe (B ++ [m - d, m - e])
  · refine List.pairwise_append.mpr ⟨hBnodup, by simp [hne], ?_⟩
    intro x hx1 y hx2
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at hx2
    rcases hx2 with rfl | rfl
    · exact fun hcon => hnotin1 (hcon ▸ hx1)
    · exact fun hcon => hnotin2 (hcon ▸ hx1)
  · intro x hx
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · exact hBsub x hx
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl
      · exact hmem1
      · exact hmem2
  · have hsumapp : ∀ l1 l2 : List Nat, (l1 ++ l2).sum = l1.sum + l2.sum := by
      intro l1 l2
      induction l1 with
      | nil => simp
      | cons a t ih => simp [List.sum_cons, ih]; omega
    rw [hsumapp, hBsum]
    simp
    omega

/-- Pair-hole injection: given a subset sum `z` of `E`, the `k` disjoint
pairs `{s+i, z-(s+i)}` (`i < k`, each with `s+i < z-(s+i) ≤ Bnd ≤ q` and
`s+i ≥ L`) inject into the holes in `[L, Bnd]`. -/
theorem pair_holes {m q c z s k L Bnd : Nat} {A : List Nat}
    (hcq : c + q = m) (hsafe : Safe m A)
    (hzsum : SubsetSum (Elist c A) z)
    (hBnd : Bnd ≤ q)
    (hpair : ∀ i < k, s + i < z - (s + i) ∧ z - (s + i) ≤ Bnd ∧ L ≤ s + i) :
    k ≤ ((List.range (Bnd + 1)).filter
      (fun d => decide (L ≤ d ∧ m - d ∉ A))).length := by
  obtain ⟨B, hBnodup, hBsub, hBsum⟩ := hzsum
  have hBsubA : ∀ x ∈ B, x ∈ A := by
    intro x hx
    have h := hBsub x hx
    rw [Elist, List.mem_filter] at h
    exact h.1
  have hBsmall : ∀ x ∈ B, x < c := by
    intro x hx
    have h := hBsub x hx
    rw [Elist, List.mem_filter] at h
    exact of_decide_eq_true h.2
  -- Choice of a hole from each pair.
  obtain ⟨f, hf⟩ : ∃ f : Nat → Nat,
      f = fun i => if m - (s + i) ∈ A then z - (s + i) else s + i := ⟨_, rfl⟩
  have hfmem : ∀ i < k, f i ∈ (List.range (Bnd + 1)).filter
      (fun d => decide (L ≤ d ∧ m - d ∉ A)) := by
    intro i hi
    have hp := hpair i hi
    rw [List.mem_filter]
    constructor
    · rw [List.mem_range]
      by_cases hmem : m - (s + i) ∈ A
      · rw [hf]; simp only [if_pos hmem]; omega
      · rw [hf]; simp only [if_neg hmem]; omega
    · apply decide_eq_true
      by_cases hmem : m - (s + i) ∈ A
      · rw [hf]; simp only [if_pos hmem]
        constructor
        · omega
        · intro hmem2
          exact pair_completion hcq hsafe hBnodup hBsubA hBsmall hBsum
            (by omega) (by omega) (by omega) (by omega) hmem hmem2
      · rw [hf]; simp only [if_neg hmem]
        exact ⟨hp.2.2, hmem⟩
  have hfinj : ∀ i ∈ List.range k, ∀ j ∈ List.range k, f i = f j → i = j := by
    intro i hi j hj hEq
    rw [List.mem_range] at hi hj
    have hpi := hpair i hi
    have hpj := hpair j hj
    have hival : f i = s + i ∨ f i = z - (s + i) := by
      rw [hf]
      by_cases hmem : m - (s + i) ∈ A <;> simp [hmem]
    have hjval : f j = s + j ∨ f j = z - (s + j) := by
      rw [hf]
      by_cases hmem : m - (s + j) ∈ A <;> simp [hmem]
    rcases hival with h1 | h1 <;> rcases hjval with h2 | h2 <;> omega
  have hlen := length_le_of_nodup_subset
    (l := (List.range k).map f)
    (m := (List.range (Bnd + 1)).filter (fun d => decide (L ≤ d ∧ m - d ∉ A)))
    (nodup_map_of_inj (List.nodup_range k) hfinj)
    (by
      intro y hy
      rw [List.mem_map] at hy
      obtain ⟨i, hi, rfl⟩ := hy
      rw [List.mem_range] at hi
      exact hfmem i hi)
  rwa [List.length_map, List.length_range] at hlen

/-- Equation (1) counting: a subset sum `z ≤ 2q` of `E` forces at least
`ceil(min(z, 2q-z)/2)` holes. -/
theorem holes_ge_of_subset_sum {m q c z : Nat} {A : List Nat}
    (hcq : c + q = m) (hsafe : Safe m A)
    (hzsum : SubsetSum (Elist c A) z) (hz : z ≤ 2 * q) :
    (min z (2 * q - z) + 1) / 2 ≤ (Holes m q A).length := by
  have h := pair_holes (s := z - q) (k := (min z (2 * q - z) + 1) / 2)
    (L := 0) (Bnd := q) hcq hsafe hzsum (Nat.le_refl q)
    (by
      intro i hi
      constructor <;> omega)
  -- The target filter is exactly `Holes` (L = 0 condition is vacuous).
  have heq : (List.range (q + 1)).filter (fun d => decide (0 ≤ d ∧ m - d ∉ A))
      = Holes m q A := by
    rw [Holes]
    apply List.filter_congr
    intro d _
    simp
  rwa [heq] at h

/-- Equation (1): under the contrary assumption `5h ≤ 2q-3`, a subset sum
`z ≤ 2q` of `E` satisfies `z ≤ 2h` or `z ≥ 2q - 2h`. -/
theorem eq1 {m q c z h : Nat} {A : List Nat}
    (hcq : c + q = m) (hsafe : Safe m A)
    (hzsum : SubsetSum (Elist c A) z) (hz : z ≤ 2 * q)
    (hh : h = (Holes m q A).length) (_hcon : 5 * h ≤ 2 * q - 3) :
    z ≤ 2 * h ∨ z ≥ 2 * q - 2 * h := by
  have hge := holes_ge_of_subset_sum hcq hsafe hzsum hz
  omega

/-- Equal length from nodup mutual containment. -/
theorem length_eq_of_nodup_subset_both {α : Type} [DecidableEq α]
    {l m : List α} (hl : l.Nodup) (hm : m.Nodup)
    (h1 : ∀ x ∈ l, x ∈ m) (h2 : ∀ x ∈ m, x ∈ l) :
    l.length = m.length :=
  Nat.le_antisymm (length_le_of_nodup_subset hl h1)
    (length_le_of_nodup_subset hm h2)

/-- Equation (2) of the corrected proof §3, including the `r=2, z=0`
endpoint edge (the `endpoint ≤ q` branch below; see `endpoint_le_iff`).

For `z ∈ ΣX`, `z ≤ q`, under `5h ≤ 2q-3`:
`ceil(z/2) + 1 - a ≤ |Y(z)| ≤ max(0, z + 4h - 2q + 3)`,
where `ceil(z/2)` is encoded as `(z+1)/2` (Nat division). -/
theorem eq2 {m q r c h a z : Nat} {A : List Nat}
    (hm : m + r = 3 * q) (hc : c + r = 2 * q) (hr : r ≤ 2) (hq : 15 ≤ q)
    (hA : A.Nodup) (hAbounds : ∀ x ∈ A, 1 ≤ x ∧ x ≤ m)
    (hsafe : Safe m A) (hcard : q + 2 ≤ A.length)
    (hh : h = (Holes m q A).length) (ha : a = (Xlist q A).length)
    (hcon : 5 * h ≤ 2 * q - 3) (hzq : z ≤ q)
    (hzsum : SubsetSum (Xlist q A) z) :
    (((z + 1) / 2 : Nat) : Int) + 1 - a ≤ (Ylist q r z A).length ∧
    ((Ylist q r z A).length : Int) ≤
      max 0 ((z : Int) + 4 * h - 2 * q + 3) := by
  have hcq : c + q = m := by omega
  have hqc : q < c := by omega
  have h2h : 2 * h ≤ q - 2 := by omega
  -- z is a subset sum of E, and z ≤ 2h by equation (1).
  have hzsumE : SubsetSum (Elist c A) z := by
    obtain ⟨B, hBnodup, hBsub, hBsum⟩ := hzsum
    refine ⟨B, hBnodup, ?_, hBsum⟩
    intro x hx
    have h := hBsub x hx
    rw [Xlist, List.mem_filter] at h
    have hxq : x ≤ q := (of_decide_eq_true h.2).2
    rw [Elist, List.mem_filter]
    exact ⟨h.1, decide_eq_true (by omega)⟩
  have hz2h : z ≤ 2 * h := by
    rcases eq1 hcq hsafe hzsumE (by omega) hh hcon with h1 | h1
    · exact h1
    · omega
  -- t = holes in [0,z]; ceil(z/2) ≤ t.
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
  have htub : t ≤ z + 1 := by
    rw [ht, hTlist]
    have h := List.length_filter_le (fun d => decide (m - d ∉ A))
      (List.range (z + 1))
    simp only [List.length_range] at h
    omega
  -- Partition A into below / central / above the Lemma-1 interval.
  obtain ⟨E1, hE1⟩ : ∃ E1, E1 = q + z + 1 - r := ⟨_, rfl⟩
  obtain ⟨Below, hBelow⟩ : ∃ L, L = A.filter (fun x => decide (x ≤ E1)) :=
    ⟨_, rfl⟩
  obtain ⟨Rest, hRest⟩ : ∃ L, L = A.filter (fun x => decide (¬ x ≤ E1)) :=
    ⟨_, rfl⟩
  obtain ⟨Central, hCentral⟩ : ∃ L, L = Rest.filter
      (fun x => decide (x ≤ m - z - 1)) := ⟨_, rfl⟩
  obtain ⟨Above, hAbove⟩ : ∃ L, L = Rest.filter
      (fun x => decide (¬ x ≤ m - z - 1)) := ⟨_, rfl⟩
  have hBelowmem : ∀ x ∈ Below, x ∈ A ∧ x ≤ E1 := by
    intro x hx
    rw [hBelow, List.mem_filter] at hx
    exact ⟨hx.1, of_decide_eq_true hx.2⟩
  have hRestmem : ∀ x ∈ Rest, x ∈ A ∧ E1 < x := by
    intro x hx
    rw [hRest, List.mem_filter] at hx
    have hnot : ¬ x ≤ E1 := of_decide_eq_true hx.2
    exact ⟨hx.1, by omega⟩
  have hCentralmem : ∀ x ∈ Central, x ∈ A ∧ E1 < x ∧ x ≤ m - z - 1 := by
    intro x hx
    rw [hCentral, List.mem_filter] at hx
    have h1 := hRestmem x hx.1
    exact ⟨h1.1, h1.2, of_decide_eq_true hx.2⟩
  have hAbovemem : ∀ x ∈ Above, x ∈ A ∧ E1 < x ∧ m - z ≤ x := by
    intro x hx
    rw [hAbove, List.mem_filter] at hx
    have h1 := hRestmem x hx.1
    have hnot : ¬ x ≤ m - z - 1 := of_decide_eq_true hx.2
    exact ⟨h1.1, h1.2, by omega⟩
  have hpart1 : Below.length + Rest.length = A.length := by
    rw [hBelow, hRest]
    exact length_filter_pred_add A
  have hpart2 : Central.length + Above.length = Rest.length := by
    rw [hCentral, hAbove]
    exact length_filter_pred_add Rest
  -- Central count ≤ q - z by Lemma 1 with u = q - z - 1.
  have hcentral : Central.length ≤ q - z := by
    have hsub : ∀ x ∈ Central,
        x ∈ A.filter (fun x => decide (c + 1 ≤ x + (q - z - 1) ∧
          x ≤ c + (q - z - 1))) := by
      intro x hx
      have h1 := hCentralmem x hx
      rw [List.mem_filter]
      refine ⟨h1.1, decide_eq_true ⟨?_, ?_⟩⟩ <;> omega
    have hle := length_le_of_nodup_subset
      (by rw [hCentral, hRest]; exact nodup_filter (nodup_filter hA)) hsub
    have hlem := lemma1_central (m := m) (q := q) (r := r) (c := c)
      (u := q - z - 1) hm hc hr (by omega) hA hsafe
    omega
  -- Above count = z + 1 - t.
  obtain ⟨D, hD⟩ : ∃ D, D = (List.range (z + 1)).filter
      (fun d => decide (¬ m - d ∉ A)) := ⟨_, rfl⟩
  have hDmem : ∀ d ∈ D, d ≤ z ∧ m - d ∈ A := by
    intro d hd
    rw [hD, List.mem_filter] at hd
    rw [List.mem_range] at hd
    have hnot : ¬ m - d ∉ A := of_decide_eq_true hd.2
    refine ⟨by omega, ?_⟩
    by_cases hmem : m - d ∈ A
    · exact hmem
    · exact absurd hmem hnot
  have htD : t + D.length = z + 1 := by
    have h := length_filter_pred_add (p := fun d => m - d ∉ A)
      (List.range (z + 1))
    rw [← hTlist, ← hD] at h
    simp only [List.length_range] at h
    omega
  have habove : Above.length = z + 1 - t := by
    have hAboveNodup : Above.Nodup := by
      rw [hAbove, hRest]; exact nodup_filter (nodup_filter hA)
    have hDNodup : D.Nodup := by
      rw [hD]; exact nodup_filter (List.nodup_range _)
    have hle1 : Above.length ≤ D.length := by
      have h := length_le_of_nodup_subset
        (l := Above.map (fun x => m - x)) (m := D)
        (nodup_map_of_inj hAboveNodup (by
          intro x hx y hy hxy
          have hxA := (hAbovemem x hx).1
          have hyA := (hAbovemem y hy).1
          have hxb := hAbounds x hxA
          have hyb := hAbounds y hyA
          omega))
        (by
          intro d hd
          rw [List.mem_map] at hd
          obtain ⟨x, hx, rfl⟩ := hd
          have h1 := hAbovemem x hx
          have hxb := hAbounds x h1.1
          rw [hD, List.mem_filter]
          constructor
          · rw [List.mem_range]; omega
          · apply decide_eq_true
            intro hnot
            apply hnot
            have heq : m - (m - x) = x := by omega
            rw [heq]
            exact h1.1)
      rwa [List.length_map] at h
    have hle2 : D.length ≤ Above.length := by
      have h := length_le_of_nodup_subset
        (l := D.map (fun d => m - d)) (m := Above)
        (nodup_map_of_inj hDNodup (by
          intro x hx y hy hxy
          have hx' := hDmem x hx
          have hy' := hDmem y hy
          omega))
        (by
          intro x hx
          rw [List.mem_map] at hx
          obtain ⟨d, hd, rfl⟩ := hx
          have h1 := hDmem d hd
          rw [hAbove, List.mem_filter]
          constructor
          · rw [hRest, List.mem_filter]
            exact ⟨h1.2, decide_eq_true (by omega)⟩
          · apply decide_eq_true
            omega)
      rwa [List.length_map] at h
    omega
  -- Hence t + 1 ≤ |Below|.
  have hbelow : t + 1 ≤ Below.length := by omega
  -- Lower bound for |Y(z)|, with the endpoint edge split explicit.
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Ylist q r z A := ⟨_, rfl⟩
  have hYmem : ∀ y ∈ Y, y ∈ A ∧ q + 1 ≤ y ∧ y ≤ E1 := by
    intro y hy
    rw [hY, Ylist, List.mem_filter] at hy
    have h2 := of_decide_eq_true hy.2
    exact ⟨hy.1, h2.1, by omega⟩
  have hlower : (((z + 1) / 2 : Nat) : Int) + 1 - a ≤ Y.length := by
    by_cases hEdge : E1 ≤ q
    · -- Edge branch: endpoint ≤ q (exactly (r,z) ∈ {(1,0),(2,0),(2,1)}
      -- by endpoint_le_iff; r=2,z=0 gives endpoint q-1). Then Y = ∅ and
      -- Below ⊆ X, so t + 1 ≤ a and the left side is ≤ 0.
      have hYempty : Y.length = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro hpos
        obtain ⟨y, hy⟩ := List.length_pos_iff_exists_mem.mp hpos
        have h1 := hYmem y hy
        omega
      have hBelowX : Below.length ≤ a := by
        rw [ha]
        apply length_le_of_nodup_subset
          (by rw [hBelow]; exact nodup_filter hA)
        intro x hx
        have h1 := hBelowmem x hx
        have hxb := hAbounds x h1.1
        rw [Xlist, List.mem_filter]
        exact ⟨h1.1, decide_eq_true ⟨hxb.1, by omega⟩⟩
      omega
    · -- Main branch: Below splits into X-part and Y-part.
      have hsplit := length_filter_pred_add (p := fun x => x ≤ q) Below
      obtain ⟨Below₁, hB₁⟩ : ∃ L, L = Below.filter (fun x => decide (x ≤ q)) :=
        ⟨_, rfl⟩
      obtain ⟨Below₂, hB₂⟩ : ∃ L, L = Below.filter (fun x => decide (¬ x ≤ q)) :=
        ⟨_, rfl⟩
      rw [← hB₁, ← hB₂] at hsplit
      have hB₁le : Below₁.length ≤ a := by
        rw [ha]
        apply length_le_of_nodup_subset
          (by rw [hB₁, hBelow]; exact nodup_filter (nodup_filter hA))
        intro x hx
        rw [hB₁, List.mem_filter] at hx
        have h1 := hBelowmem x hx.1
        have hxb := hAbounds x h1.1
        rw [Xlist, List.mem_filter]
        exact ⟨h1.1, decide_eq_true ⟨hxb.1, of_decide_eq_true hx.2⟩⟩
      have hB₂eq : Below₂.length = Y.length := by
        apply length_eq_of_nodup_subset_both
          (by rw [hB₂, hBelow]; exact nodup_filter (nodup_filter hA))
          (by rw [hY, Ylist]; exact nodup_filter hA)
        · intro x hx
          rw [hB₂, List.mem_filter] at hx
          have h1 := hBelowmem x hx.1
          have hnot : ¬ x ≤ q := of_decide_eq_true hx.2
          rw [hY, Ylist, List.mem_filter]
          exact ⟨h1.1, decide_eq_true ⟨by omega, by omega⟩⟩
        · intro y hy
          have h1 := hYmem y hy
          rw [hB₂, List.mem_filter]
          constructor
          · rw [hBelow, List.mem_filter]
            exact ⟨h1.1, decide_eq_true h1.2.2⟩
          · apply decide_eq_true
            omega
      omega
  -- Upper bound for |Y(z)|.
  have hupper : (Y.length : Int) ≤ max 0 ((z : Int) + 4 * h - 2 * q + 3) := by
    by_cases hYempty : Y = []
    · subst hYempty
      simp only [List.length_nil]
      omega
    · -- Every y ∈ Y lies in [2q-2h, z+2h+2].
      have hYbounds : ∀ y ∈ Y, 2 * q - 2 * h ≤ y ∧ y ≤ z + 2 * h + 2 := by
        intro y hy
        have h1 := hYmem y hy
        -- y is a subset sum of E (singleton), y ≤ 2q.
        have hysumE : SubsetSum (Elist c A) y := by
          refine ⟨[y], by simp, ?_, by simp⟩
          intro x hx
          simp only [List.mem_singleton] at hx
          subst hx
          rw [Elist, List.mem_filter]
          exact ⟨h1.1, decide_eq_true (by omega)⟩
        have hylo : 2 * q - 2 * h ≤ y := by
          rcases eq1 hcq hsafe hysumE (by omega) hh hcon with hle | hge
          · omega
          · exact hge
        -- Pair-hole count for y in [z+1, q].
        obtain ⟨k, hk⟩ : ∃ k, k = (y - 2 * z - 1) / 2 := ⟨_, rfl⟩
        have hkge : k ≤ h - t := by
          have hpair := pair_holes (s := z + 1) (k := k) (L := z + 1) (Bnd := q)
            hcq hsafe hysumE (Nat.le_refl q)
            (by intro i hi; constructor <;> omega)
          -- Holes split into [0,z] (count t) and [z+1,q].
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
        constructor
        · exact hylo
        · omega
      have hcount : (Y.length : Int) ≤ (z : Int) + 4 * h - 2 * q + 3 := by
        obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil Y hYempty
        have hyb := hYbounds y hy
        have h := length_le_interval (l := Y.map (fun y : Nat => (y : Int)))
          (a := 2 * q - 2 * h) (b := z + 2 * h + 2) (by omega)
          (nodup_map_of_inj (by rw [hY, Ylist]; exact nodup_filter hA)
            (by intro x _ y _ hxy; omega))
          (by
            intro w hw
            rw [List.mem_map] at hw
            obtain ⟨y, hy, rfl⟩ := hw
            have h2 := hYbounds y hy
            constructor <;> omega)
        simp only [List.length_map] at h
        omega
      omega
  exact ⟨by rwa [hY] at hlower, by rwa [hY] at hupper⟩

/-- The `r=2, z=0` edge explicitly: endpoint `q-1`, so `Y(0)` is empty. -/
theorem ylist_r2_z0_empty (q : Nat) (A : List Nat) :
    (Ylist q 2 0 A).length = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hpos
  obtain ⟨y, hy⟩ := List.length_pos_iff_exists_mem.mp hpos
  rw [Ylist, List.mem_filter] at hy
  have h2 := of_decide_eq_true hy.2
  omega

/-- Equation (3) of the corrected proof §3, derived from equation (2). -/
theorem eq3 {m q r c h a z : Nat} {A : List Nat}
    (hm : m + r = 3 * q) (hc : c + r = 2 * q) (hr : r ≤ 2) (hq : 15 ≤ q)
    (hA : A.Nodup) (hAbounds : ∀ x ∈ A, 1 ≤ x ∧ x ≤ m)
    (hsafe : Safe m A) (hcard : q + 2 ≤ A.length)
    (hh : h = (Holes m q A).length) (ha : a = (Xlist q A).length)
    (hcon : 5 * h ≤ 2 * q - 3) (hzq : z ≤ q)
    (hzsum : SubsetSum (Xlist q A) z) (hz : (2 * a : Int) - 2 < z) :
    (z : Int) ≥ 4 * q - 8 * h - 4 - 2 * a ∧
    (z : Int) ≥ 2 * h + 2 - 2 * a := by
  have h2 := eq2 hm hc hr hq hA hAbounds hsafe hcard hh ha hcon hzq hzsum
  constructor <;> omega



/-- `H = [c, m]` as a list `c, c+1, …, c+q` (audit encoding). -/
def Hlist (c q : Nat) : List Nat :=
  (List.range (q + 1)).map (fun d => c + d)

/-- Faithfulness: hole-index count equals `|H \ A|` when `c + q = m`.
`Holes` counts `d ∈ [0,q]` with `m-d ∉ A`; `Hlist` filtered by `∉ A`
counts `x ∈ [c,m]` with `x ∉ A`; `d ↦ m-d` and `x ↦ m-x` are inverse
injections. -/
theorem holes_length_eq (m q c : Nat) (A : List Nat) (hcq : c + q = m) :
    (Holes m q A).length =
      ((Hlist c q).filter (fun x => decide (x ∉ A))).length := by
  have hHmem : ∀ x ∈ (Hlist c q).filter (fun x => decide (x ∉ A)),
      c ≤ x ∧ x ≤ m ∧ x ∉ A := by
    intro x hx
    rw [List.mem_filter] at hx
    rw [Hlist, List.mem_map] at hx
    obtain ⟨⟨d, hd, rfl⟩, hnot⟩ := hx
    rw [List.mem_range] at hd
    exact ⟨by omega, by omega, of_decide_eq_true hnot⟩
  have hHolemem : ∀ d ∈ Holes m q A, d ≤ q ∧ m - d ∉ A := by
    intro d hd
    rw [Holes, List.mem_filter] at hd
    rw [List.mem_range] at hd
    exact ⟨by omega, of_decide_eq_true hd.2⟩
  apply Nat.le_antisymm
  · have h := length_le_of_nodup_subset
      (l := (Holes m q A).map (fun d => m - d))
      (m := (Hlist c q).filter (fun x => decide (x ∉ A)))
      (nodup_map_of_inj (by rw [Holes]; exact nodup_filter (List.nodup_range _))
        (by
          intro x hx y hy hxy
          have hx' := hHolemem x hx
          have hy' := hHolemem y hy
          omega))
      (by
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨d, hd, rfl⟩ := hx
        have h1 := hHolemem d hd
        rw [List.mem_filter]
        constructor
        · rw [Hlist, List.mem_map]
          exact ⟨q - d, by rw [List.mem_range]; omega, by omega⟩
        · exact decide_eq_true h1.2)
    rwa [List.length_map] at h
  · have h := length_le_of_nodup_subset
      (l := ((Hlist c q).filter (fun x => decide (x ∉ A))).map (fun x => m - x))
      (m := Holes m q A)
      (nodup_map_of_inj
        (nodup_filter (by
          rw [Hlist]
          apply nodup_map_of_inj (List.nodup_range _)
          intro x _ y _ hxy; omega))
        (by
          intro x hx y hy hxy
          have hx' := hHmem x hx
          have hy' := hHmem y hy
          omega))
      (by
        intro d hd
        rw [List.mem_map] at hd
        obtain ⟨x, hx, rfl⟩ := hd
        have h1 := hHmem x hx
        rw [Holes, List.mem_filter]
        constructor
        · rw [List.mem_range]; omega
        · apply decide_eq_true
          have heq : m - (m - x) = x := by omega
          rw [heq]
          exact h1.2.2)
    rwa [List.length_map] at h

end Erdos361Core


#print axioms Erdos361Core.lemma1_PN
#print axioms Erdos361Core.lemma1_shifted
#print axioms Erdos361Core.lemma1_central
#print axioms Erdos361Core.pair_completion
#print axioms Erdos361Core.pair_holes
#print axioms Erdos361Core.holes_ge_of_subset_sum
#print axioms Erdos361Core.eq1
#print axioms Erdos361Core.endpoint_le_iff
#print axioms Erdos361Core.eq2
#print axioms Erdos361Core.ylist_r2_z0_empty
#print axioms Erdos361Core.eq3
#print axioms Erdos361Core.holes_length_eq
