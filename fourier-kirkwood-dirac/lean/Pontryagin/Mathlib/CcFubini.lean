module
/- Copyright (c) 2026 The pontryagin contributors. Apache License 2.0.
Modified for Lean 4.36.0. See PONTRYAGIN-NOTICE.md and LICENSE-PONTRYAGIN.txt. -/

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

open Function MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

section Slices

variable {E : Type*} [Zero E] {F : X → Y → E}

theorem _root_.HasCompactSupport.uncurry_left [R1Space Y] (x : X)
    (hFsupp : HasCompactSupport (uncurry F)) : HasCompactSupport (F x) :=
  HasCompactSupport.intro (hFsupp.isCompact.image continuous_snd) fun y hy ↦ by
    by_contra h
    have : (x, y) ∈ Function.support (uncurry F) := h
    exact hy (Set.mem_image_of_mem _ (subset_tsupport _ this))

theorem _root_.HasCompactSupport.uncurry_right [R1Space X] (y : Y)
    (hFsupp : HasCompactSupport (uncurry F)) : HasCompactSupport fun x ↦ F x y :=
  HasCompactSupport.intro (hFsupp.isCompact.image continuous_fst) fun x hx ↦ by
    by_contra h
    have : (x, y) ∈ Function.support (uncurry F) := h
    exact hx (Set.mem_image_of_mem _ (subset_tsupport _ this))

theorem _root_.HasCompactSupport.exists_support_subset_prod
    (hFsupp : HasCompactSupport (uncurry F)) :
    ∃ K₁ K₂, IsCompact K₁ ∧ IsCompact K₂ ∧ Function.support (uncurry F) ⊆ K₁ ×ˢ K₂ :=
  ⟨_, _, hFsupp.isCompact.image continuous_fst, hFsupp.isCompact.image continuous_snd,
    (subset_tsupport _).trans Set.subset_prod⟩

end Slices

section Integrals

variable {E : Type*} [NormedAddCommGroup E] {F : X → Y → E}
  {mX : MeasurableSpace X} {mY : MeasurableSpace Y} {μ : Measure X} {ν : Measure Y}

theorem _root_.Continuous.integrable_uncurry_left [OpensMeasurableSpace Y] [R1Space Y]
    [IsFiniteMeasureOnCompacts ν] (hF : Continuous (uncurry F))
    (hFsupp : HasCompactSupport (uncurry F)) (x : X) :
    Integrable (F x) ν :=
  (hF.uncurry_left x).integrable_of_hasCompactSupport (hFsupp.uncurry_left x)

theorem _root_.Continuous.integrable_uncurry_right [OpensMeasurableSpace X] [R1Space X]
    [IsFiniteMeasureOnCompacts μ] (hF : Continuous (uncurry F))
    (hFsupp : HasCompactSupport (uncurry F)) (y : Y) :
    Integrable (fun x ↦ F x y) μ :=
  (hF.uncurry_right y).integrable_of_hasCompactSupport (hFsupp.uncurry_right y)

variable [NormedSpace ℝ E]

theorem continuous_integral_right [OpensMeasurableSpace Y] [IsFiniteMeasureOnCompacts ν]
    (hF : Continuous (uncurry F)) (hFsupp : HasCompactSupport (uncurry F)) :
    Continuous fun x ↦ ∫ y, F x y ∂ν := by
  rw [← continuousOn_univ]
  refine continuousOn_integral_of_compact_support (hFsupp.isCompact.image continuous_snd)
    hF.continuousOn fun p y _ hy ↦ ?_
  by_contra h
  have : (p, y) ∈ Function.support (uncurry F) := h
  exact hy (Set.mem_image_of_mem _ (subset_tsupport _ this))

theorem continuous_integral_left [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ]
    (hF : Continuous (uncurry F)) (hFsupp : HasCompactSupport (uncurry F)) :
    Continuous fun y ↦ ∫ x, F x y ∂μ := by
  rw [← continuousOn_univ]
  refine continuousOn_integral_of_compact_support (f := fun y x ↦ F x y)
    (hFsupp.isCompact.image continuous_fst) (hF.comp continuous_swap).continuousOn
    fun q x _ hx ↦ ?_
  by_contra h
  have : (x, q) ∈ Function.support (uncurry F) := h
  exact hx (Set.mem_image_of_mem _ (subset_tsupport _ this))

theorem hasCompactSupport_integral_right [R1Space X]
    (hFsupp : HasCompactSupport (uncurry F)) :
    HasCompactSupport fun x ↦ ∫ y, F x y ∂ν :=
  HasCompactSupport.intro (hFsupp.isCompact.image continuous_fst) fun x hx ↦ by
    have h : ∀ y, F x y = 0 := fun y ↦ by
      by_contra h
      have : (x, y) ∈ Function.support (uncurry F) := h
      exact hx (Set.mem_image_of_mem _ (subset_tsupport _ this))
    simp [h]

theorem hasCompactSupport_integral_left [R1Space Y]
    (hFsupp : HasCompactSupport (uncurry F)) :
    HasCompactSupport fun y ↦ ∫ x, F x y ∂μ :=
  HasCompactSupport.intro (hFsupp.isCompact.image continuous_snd) fun y hy ↦ by
    have h : ∀ x, F x y = 0 := fun x ↦ by
      by_contra h
      have : (x, y) ∈ Function.support (uncurry F) := h
      exact hy (Set.mem_image_of_mem _ (subset_tsupport _ this))
    simp [h]

theorem integrable_integral_right [OpensMeasurableSpace X] [OpensMeasurableSpace Y]
    [R1Space X] [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    (hF : Continuous (uncurry F)) (hFsupp : HasCompactSupport (uncurry F)) :
    Integrable (fun x ↦ ∫ y, F x y ∂ν) μ :=
  (continuous_integral_right hF hFsupp).integrable_of_hasCompactSupport
    (hasCompactSupport_integral_right hFsupp)

theorem integrable_integral_left [OpensMeasurableSpace X] [OpensMeasurableSpace Y]
    [R1Space Y] [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    (hF : Continuous (uncurry F)) (hFsupp : HasCompactSupport (uncurry F)) :
    Integrable (fun y ↦ ∫ x, F x y ∂μ) ν :=
  (continuous_integral_left hF hFsupp).integrable_of_hasCompactSupport
    (hasCompactSupport_integral_left hFsupp)

omit [TopologicalSpace X] [TopologicalSpace Y] in

theorem norm_integral_integral_le_of_support_subset {K₁ : Set X} {K₂ : Set Y}
    (h₁ : μ K₁ ≠ ∞) (h₂ : ν K₂ ≠ ∞)
    (hsupp : Function.support (uncurry F) ⊆ K₁ ×ˢ K₂) {C : ℝ} (hC : ∀ x y, ‖F x y‖ ≤ C) :
    ‖∫ x, ∫ y, F x y ∂ν ∂μ‖ ≤ C * μ.real K₁ * ν.real K₂ := by
  have h₀ : ∀ x y, x ∉ K₁ ∨ y ∉ K₂ → F x y = 0 := by
    intro x y hxy
    by_contra h
    have hs : (x, y) ∈ Function.support (uncurry F) := h
    rcases hxy with hx | hy
    · exact hx (hsupp hs).1
    · exact hy (hsupp hs).2
  have hinner : ∀ x, ‖∫ y, F x y ∂ν‖ ≤ C * ν.real K₂ := fun x ↦ by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ h₀ x y (Or.inr hy)]
    exact norm_setIntegral_le_of_norm_le_const h₂.lt_top fun y _ ↦ hC x y
  have houter : ∀ x ∉ K₁, (∫ y, F x y ∂ν) = 0 := fun x hx ↦ by
    have h : ∀ y, F x y = 0 := fun y ↦ h₀ x y (Or.inl hx)
    simp [h]
  calc ‖∫ x, ∫ y, F x y ∂ν ∂μ‖
      = ‖∫ x in K₁, ∫ y, F x y ∂ν ∂μ‖ := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero houter]
    _ ≤ C * ν.real K₂ * μ.real K₁ :=
        norm_setIntegral_le_of_norm_le_const h₁.lt_top fun x _ ↦ hinner x
    _ = C * μ.real K₁ * ν.real K₂ := by ring

end Integrals

end MeasureTheory
