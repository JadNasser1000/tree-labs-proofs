module

public import RingObstruction.Imports

/-!
# The endpoint argument for an abstract lifted cut function (steps 6-7)

`s` is a symmetric submodular function on sets of integer positions which only sees the
positions in `[a, b]`. If adjacent pairs and the triples `{m, m+2, m+3}` are additive and the
windows `{m-1, m, m+1}` cost in total at most twice the singletons, the singletons all vanish.
-/

@[expose] public section

namespace RingObs

open Finset

theorem sum_shift (f : ℤ → ℝ) (A B c : ℤ) :
    ∑ i ∈ Icc A B, f (i + c) = ∑ m ∈ Icc (A + c) (B + c), f m := by
  rw [← map_add_right_Icc, sum_map]
  rfl

theorem sum_tele (φ : ℤ → ℝ) (A B : ℤ) (h : A ≤ B + 1) :
    ∑ i ∈ Icc A B, (φ i - φ (i + 1)) = φ A - φ (B + 1) := by
  rw [sum_sub_distrib, sum_shift φ A B 1]
  have e1 : Icc A (B + 1) = insert (B + 1) (Icc A B) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  have e2 : Icc A (B + 1) = insert A (Icc (A + 1) (B + 1)) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  have h1 : ∑ i ∈ Icc A (B + 1), φ i = φ (B + 1) + ∑ i ∈ Icc A B, φ i := by
    rw [e1, sum_insert (by simp)]
  have h2 : ∑ i ∈ Icc A (B + 1), φ i = φ A + ∑ i ∈ Icc (A + 1) (B + 1), φ i := by
    rw [e2, sum_insert (by simp)]
  linarith

section

variable (s : Set ℤ → ℝ)
  (hsub : ∀ X Y, s (X ∩ Y) + s (X ∪ Y) ≤ s X + s Y)
  (hnn : ∀ X, 0 ≤ s X)
  (hempty : s ∅ = 0)

include hsub hnn in
theorem subadd (X Y : Set ℤ) : s (X ∪ Y) ≤ s X + s Y := by
  linarith [hsub X Y, hnn (X ∩ Y)]

include hsub hnn hempty in
theorem finset_subadd (F : Finset ℤ) : s (↑F) ≤ ∑ m ∈ F, s {m} := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [hempty]
  | insert x F hx ih =>
    rw [sum_insert hx, coe_insert, Set.insert_eq]
    linarith [subadd s hsub hnn {x} (↑F)]

include hsub hnn hempty in
theorem abstract_contra (a b : ℤ)
    (hsymm : ∀ X, s Xᶜ = s X)
    (hloc : ∀ X Y : Set ℤ, (∀ m, a ≤ m → m ≤ b → (m ∈ X ↔ m ∈ Y)) → s X = s Y)
    (hpair : ∀ m, s (Set.Icc m (m + 1)) = s {m} + s {m + 1})
    (htrip : ∀ m, s {m, m + 2, m + 3} = s {m} + s {m + 2} + s {m + 3})
    (hwin : ∀ A B, ∑ m ∈ Icc A B, s (Set.Icc (m - 1) (m + 1)) ≤ 2 * ∑ m ∈ Icc a b, s {m})
    (hpos : 0 < ∑ m ∈ Icc a b, s {m}) : False := by
  have hsa := subadd s hsub hnn
  have hab : a ≤ b := by
    by_contra h
    rw [Icc_eq_empty (by omega), sum_empty] at hpos
    exact lt_irrefl _ hpos
  have hd0 : ∀ m, (m < a ∨ b < m) → s {m} = 0 := by
    intro m hm
    rw [hloc {m} ∅ (by
      intro x hx1 hx2
      simp only [Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      omega), hempty]
  have hD : ∀ A B, A ≤ a → b ≤ B → ∑ m ∈ Icc A B, s {m} = ∑ m ∈ Icc a b, s {m} := by
    intro A B hA hB
    refine (sum_subset (Icc_subset_Icc hA hB) fun m hm hm' => hd0 m ?_).symm
    rw [mem_Icc] at hm hm'
    omega
  have huniv : s Set.univ = 0 := by rw [← Set.compl_empty, hsymm, hempty]
  -- the two submodularity sandwiches
  have h1 : ∀ i j, i ≤ j → s (Set.Ici i) - s (Set.Ici (i + 1))
      ≤ s (Set.Icc i j) - s (Set.Icc (i + 1) j) := by
    intro i j hij
    have := hsub (Set.Icc i j) (Set.Ici (i + 1))
    have e1 : Set.Icc i j ∩ Set.Ici (i + 1) = Set.Icc (i + 1) j := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici]; omega
    have e2 : Set.Icc i j ∪ Set.Ici (i + 1) = Set.Ici i := by
      ext x; simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]; omega
    rw [e1, e2] at this
    linarith
  have h2 : ∀ i j, i + 2 ≤ j → s (Set.Icc i j) - s (Set.Icc (i + 1) j)
      ≤ s (Set.Icc i (i + 2)) - s (Set.Icc (i + 1) (i + 2)) := by
    intro i j hij
    have := hsub (Set.Icc i (i + 2)) (Set.Icc (i + 1) j)
    have e1 : Set.Icc i (i + 2) ∩ Set.Icc (i + 1) j = Set.Icc (i + 1) (i + 2) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Icc]; omega
    have e2 : Set.Icc i (i + 2) ∪ Set.Icc (i + 1) j = Set.Icc i j := by
      ext x; simp only [Set.mem_union, Set.mem_Icc]; omega
    rw [e1, e2] at this
    linarith
  have hp' : ∀ i, s (Set.Icc (i + 1) (i + 2)) = s {i + 1} + s {i + 2} := by
    intro i
    have := hpair (i + 1)
    rwa [show i + 1 + 1 = i + 2 by ring] at this
  -- the slack sum vanishes
  have hsum : ∑ i ∈ Icc (a - 2) (b + 1),
      ((s (Set.Icc i (i + 2)) - s (Set.Icc (i + 1) (i + 2)))
        - (s (Set.Ici i) - s (Set.Ici (i + 1)))) ≤ 0 := by
    rw [sum_sub_distrib, sum_sub_distrib]
    have A1 : ∑ i ∈ Icc (a - 2) (b + 1), s (Set.Icc i (i + 2)) ≤ 2 * ∑ m ∈ Icc a b, s {m} := by
      have := sum_shift (fun m => s (Set.Icc (m - 1) (m + 1))) (a - 2) (b + 1) 1
      have e : ∀ i : ℤ, Set.Icc (i + 1 - 1) (i + 1 + 1) = Set.Icc i (i + 2) := fun i => by
        congr 1 <;> ring
      simp only [e] at this
      rw [this]
      exact hwin _ _
    have A2 : ∑ i ∈ Icc (a - 2) (b + 1), s (Set.Icc (i + 1) (i + 2))
        = 2 * ∑ m ∈ Icc a b, s {m} := by
      have e1 := hD (a - 2 + 1) (b + 1 + 1) (by omega) (by omega)
      have e2 := hD (a - 2 + 2) (b + 1 + 2) (by omega) (by omega)
      rw [sum_congr rfl fun i _ => hp' i, sum_add_distrib,
        sum_shift (fun m => s {m}) (a - 2) (b + 1) 1,
        sum_shift (fun m => s {m}) (a - 2) (b + 1) 2, e1, e2]
      ring
    have A3 : ∑ i ∈ Icc (a - 2) (b + 1), (s (Set.Ici i) - s (Set.Ici (i + 1))) = 0 := by
      rw [sum_tele (fun i => s (Set.Ici i)) (a - 2) (b + 1) (by omega)]
      have e1 : s (Set.Ici (a - 2)) = 0 := by
        rw [hloc (Set.Ici (a - 2)) Set.univ (by
          intro m h1 h2
          simp only [Set.mem_Ici, Set.mem_univ, iff_true]
          omega), huniv]
      have e2 : s (Set.Ici (b + 1 + 1)) = 0 := by
        rw [hloc (Set.Ici (b + 1 + 1)) ∅ (by
          intro m h1 h2
          simp only [Set.mem_Ici, Set.mem_empty_iff_false, iff_false]
          omega), hempty]
      rw [e1, e2, sub_zero]
    linarith
  have hkey := (sum_eq_zero_iff_of_nonneg (fun i _ => by
      have := h1 i (i + 2) (by omega)
      linarith)).mp (le_antisymm hsum (sum_nonneg fun i _ => by
      have := h1 i (i + 2) (by omega)
      linarith))
  have hE : ∀ i j, a - 2 ≤ i → i ≤ b + 1 → i + 2 ≤ j →
      s (Set.Icc i j) - s (Set.Icc (i + 1) j) = s (Set.Ici i) - s (Set.Ici (i + 1)) := by
    intro i j hi1 hi2 hij
    have k := hkey i (mem_Icc.mpr ⟨hi1, hi2⟩)
    have := h1 i j (by omega)
    have := h2 i j hij
    linarith
  -- the leftmost position of positive cost
  have hex : ∃ m ∈ Icc a b, 0 < s {m} := by
    by_contra h
    exact absurd hpos (not_lt.mpr (sum_nonpos fun m hm => not_lt.mp fun hp => h ⟨m, hm, hp⟩))
  obtain ⟨m1, hm1, hm1pos⟩ := hex
  obtain ⟨m0, hm0, hmin⟩ := exists_min_image ((Icc a b).filter fun m => 0 < s {m}) id
    ⟨m1, mem_filter.mpr ⟨hm1, hm1pos⟩⟩
  rw [mem_filter, mem_Icc] at hm0
  obtain ⟨⟨ha0, hb0⟩, hp⟩ := hm0
  have hz : s (Set.Iio m0) = 0 := by
    apply le_antisymm _ (hnn _)
    rw [hloc (Set.Iio m0) (↑(Icc a (m0 - 1))) (by
      intro m h1 h2
      simp only [Set.mem_Iio, coe_Icc, Set.mem_Icc]
      omega)]
    refine (finset_subadd s hsub hnn hempty _).trans (sum_nonpos fun m hm => ?_)
    rw [mem_Icc] at hm
    by_contra hpos'
    have := hmin m (mem_filter.mpr ⟨mem_Icc.mpr ⟨hm.1, by omega⟩, not_le.mp hpos'⟩)
    simp only [id] at this
    omega
  have E1 := hE m0 (m0 + 3) (by omega) (by omega) (by omega)
  have E2 := hE (m0 + 1) (m0 + 3) (by omega) (by omega) (by omega)
  rw [show m0 + 1 + 1 = m0 + 2 by ring] at E2
  have z1 : s (Set.Ici m0) = 0 := by rw [← Set.compl_Iio, hsymm, hz]
  have z2 : s (Set.Ici (m0 + 2)) = s {m0} + s {m0 + 1} := by
    rw [← hpair m0, ← Set.compl_Iio, hsymm]
    apply le_antisymm
    · have e : Set.Iio (m0 + 2) = Set.Icc m0 (m0 + 1) ∪ Set.Iio m0 := by
        ext x; simp only [Set.mem_Iio, Set.mem_union, Set.mem_Icc]; omega
      rw [e]
      linarith [hsa (Set.Icc m0 (m0 + 1)) (Set.Iio m0)]
    · have e : (Set.Icc m0 (m0 + 1))ᶜ = (Set.Iio (m0 + 2))ᶜ ∪ Set.Iio m0 := by
        ext x
        simp only [Set.mem_compl_iff, Set.mem_Iio, Set.mem_union, Set.mem_Icc]
        omega
      have := hsa (Set.Iio (m0 + 2))ᶜ (Set.Iio m0)
      rw [← e, hsymm, hsymm] at this
      linarith
  have z3 : s (Set.Icc (m0 + 2) (m0 + 3)) = s {m0 + 2} + s {m0 + 3} := by
    have := hpair (m0 + 2)
    rwa [show m0 + 2 + 1 = m0 + 3 by ring] at this
  have z4 : s {m0, m0 + 2, m0 + 3} ≤ s (Set.Icc m0 (m0 + 3)) + s {m0 + 1} := by
    have e : ({m0, m0 + 2, m0 + 3} : Set ℤ)ᶜ = (Set.Icc m0 (m0 + 3))ᶜ ∪ {m0 + 1} := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union,
        Set.mem_Icc]
      omega
    have := hsa (Set.Icc m0 (m0 + 3))ᶜ {m0 + 1}
    rw [← e, hsymm, hsymm] at this
    exact this
  have z5 := htrip m0
  linarith

end

end RingObs
