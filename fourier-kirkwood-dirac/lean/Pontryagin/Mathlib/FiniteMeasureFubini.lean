module
/- Copyright (c) 2026 The pontryagin contributors. Apache License 2.0.
Modified for Lean 4.36.0. See PONTRYAGIN-NOTICE.md and LICENSE-PONTRYAGIN.txt. -/

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.UrysohnsLemma
public import Pontryagin.Mathlib.CcFubini

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {mX : MeasurableSpace X} {mY : MeasurableSpace Y}
  {μ σ : Measure X} {ν : Measure Y} {F : X → Y → E}

theorem continuous_integral_right_of_forall_compl_eq_zero
    [OpensMeasurableSpace Y] [IsFiniteMeasureOnCompacts ν]
    (hF : Continuous (uncurry F)) {K : Set Y} (hK : IsCompact K)
    (hsupp : ∀ x y, y ∉ K → F x y = 0) :
    Continuous fun x ↦ ∫ y, F x y ∂ν := by
  rw [← continuousOn_univ]
  exact continuousOn_integral_of_compact_support hK hF.continuousOn
    fun x y _ hy ↦ hsupp x y hy

theorem continuous_integral_left_of_forall_compl_eq_zero
    [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ]
    (hF : Continuous (uncurry F)) {K : Set X} (hK : IsCompact K)
    (hsupp : ∀ x y, x ∉ K → F x y = 0) :
    Continuous fun y ↦ ∫ x, F x y ∂μ := by
  rw [← continuousOn_univ]
  exact continuousOn_integral_of_compact_support (f := fun y x ↦ F x y) hK
    (hF.comp continuous_swap).continuousOn fun y x _ hx ↦ hsupp x y hx

theorem integral_integral_swap_of_finite_of_compactSupport
    [T2Space X] [LocallyCompactSpace X] [R1Space Y]
    [OpensMeasurableSpace X] [OpensMeasurableSpace Y]
    [IsFiniteMeasure σ] [σ.InnerRegularCompactLTTop] [IsFiniteMeasureOnCompacts ν]
    (hF : Continuous (uncurry F)) {C : ℝ} (hC : ∀ x y, ‖F x y‖ ≤ C)
    {K : Set Y} (hK : IsCompact K) (hsupp : ∀ x y, y ∉ K → F x y = 0) :
    ∫ x, ∫ y, F x y ∂ν ∂σ = ∫ y, ∫ x, F x y ∂σ ∂ν := by
  
  have hcpt : ∀ n : ℕ, ∃ L, L ⊆ univ ∧ IsCompact L ∧ σ univ < σ L + (n : ℝ≥0∞)⁻¹ := fun n ↦
    MeasurableSet.univ.exists_isCompact_lt_add (measure_ne_top σ _)
      (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n))
  choose L hLsub hLcomp hLlt using hcpt
  set Ks : ℕ → Set X := fun n ↦ ⋃ m ∈ Finset.range (n + 1), L m with hKs
  have hKscomp : ∀ n, IsCompact (Ks n) := fun n ↦
    (Finset.range (n + 1)).isCompact_biUnion fun m _ ↦ hLcomp m
  have hKsmono : Monotone Ks := fun a b hab x hx ↦ by
    simp only [hKs, mem_iUnion, Finset.mem_range, exists_prop] at hx ⊢
    obtain ⟨m, hm, hxm⟩ := hx
    exact ⟨m, by omega, hxm⟩
  have hKscompl : ∀ n, σ (Ks n)ᶜ ≤ (n : ℝ≥0∞)⁻¹ := by
    intro n
    have hLK : L n ⊆ Ks n := fun x hx ↦ by
      simp only [hKs, mem_iUnion, Finset.mem_range, exists_prop]
      exact ⟨n, by omega, hx⟩
    refine (measure_mono (compl_subset_compl.2 hLK)).trans ?_
    rw [measure_compl (hLcomp n).isClosed.measurableSet (measure_ne_top σ _)]
    exact tsub_le_iff_left.2 (hLlt n).le
  
  choose φ hφ1 hφ0 hφsupp hφ01 using fun n ↦
    exists_continuous_one_zero_of_isCompact (hKscomp n) isClosed_empty (disjoint_empty _)
  have hφnorm : ∀ n x, ‖φ n x‖ ≤ 1 := fun n x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hφ01 n x).1]
    exact (hφ01 n x).2
  
  have hae : ∀ᵐ x ∂σ, ∀ᶠ n in atTop, φ n x = 1 := by
    have h0 : σ (⋃ n, Ks n)ᶜ = 0 := by
      rw [compl_iUnion]
      by_contra h
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt h
      exact absurd ((measure_mono (iInter_subset _ n)).trans (hKscompl n)) (not_le.2 hn)
    have hmem : ∀ᵐ x ∂σ, x ∈ ⋃ n, Ks n := by
      rw [ae_iff]
      exact h0
    filter_upwards [hmem] with x hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    exact eventually_atTop.2 ⟨n, fun m hm ↦ hφ1 m (hKsmono hm hn)⟩

  have hFncont : ∀ n, Continuous (uncurry fun x y ↦ φ n x • F x y) := fun n ↦
    ((φ n).continuous.comp continuous_fst).smul hF
  have hFnsupp : ∀ n, HasCompactSupport (uncurry fun x y ↦ φ n x • F x y) := by
    intro n
    apply HasCompactSupport.intro' ((hφsupp n).isCompact.prod hK.closure)
      ((isClosed_tsupport _).prod isClosed_closure)
    rintro ⟨x, y⟩ hxy
    rw [uncurry_apply_pair]
    by_cases hx : x ∈ tsupport (φ n)
    · have hy : y ∉ K := fun hyK ↦ hxy (mk_mem_prod hx (subset_closure hyK))
      rw [hsupp x y hy, smul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have hswap : ∀ n : ℕ, ∫ x, ∫ y, φ n x • F x y ∂ν ∂σ = ∫ y, ∫ x, φ n x • F x y ∂σ ∂ν :=
    fun n ↦ integral_integral_swap_of_hasCompactSupport (hFncont n) (hFnsupp n)
  
  have hg : Continuous fun x ↦ ∫ y, F x y ∂ν :=
    continuous_integral_right_of_forall_compl_eq_zero hF hK hsupp
  have hg_bound : ∀ x, ‖∫ y, F x y ∂ν‖ ≤ C * ν.real K := fun x ↦ by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ hsupp x y hy]
    exact norm_setIntegral_le_of_norm_le_const hK.measure_lt_top fun y _ ↦ hC x y
  
  have hLHS : Tendsto (fun n ↦ ∫ x, ∫ y, φ n x • F x y ∂ν ∂σ) atTop
      (𝓝 (∫ x, ∫ y, F x y ∂ν ∂σ)) := by
    have hmain : Tendsto (fun n ↦ ∫ x, φ n x • ∫ y, F x y ∂ν ∂σ) atTop
        (𝓝 (∫ x, ∫ y, F x y ∂ν ∂σ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ C * ν.real K)
        (fun n ↦ (((φ n).continuous.smul hg).integrable_of_hasCompactSupport
          (hφsupp n).smul_right).aestronglyMeasurable)
        (integrable_const _) (fun n ↦ ae_of_all _ fun x ↦ ?_) ?_
      · rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hφnorm n x)).trans (hg_bound x)
      · filter_upwards [hae] with x hx
        refine Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [hx] with n hn
        rw [hn, one_smul]
    refine hmain.congr fun n ↦ integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    exact (integral_smul (φ n x) (F x)).symm

  have hGncont : ∀ n, Continuous fun y ↦ ∫ x, φ n x • F x y ∂σ := fun n ↦
    continuous_integral_left_of_forall_compl_eq_zero (hFncont n) (hφsupp n).isCompact
      fun x y hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have hGnsupp : ∀ n, HasCompactSupport fun y ↦ ∫ x, φ n x • F x y ∂σ := fun n ↦
    HasCompactSupport.intro' hK.closure isClosed_closure fun y hy ↦ by
      have h : ∀ x, φ n x • F x y = 0 := fun x ↦ by
        rw [hsupp x y fun hyK ↦ hy (subset_closure hyK), smul_zero]
      simp [h]
  have hRHS : Tendsto (fun n ↦ ∫ y, ∫ x, φ n x • F x y ∂σ ∂ν) atTop
      (𝓝 (∫ y, ∫ x, F x y ∂σ ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence
      ((closure K).indicator fun _ ↦ C * σ.real univ)
      (fun n ↦ ((hGncont n).integrable_of_hasCompactSupport
        (hGnsupp n)).aestronglyMeasurable) ?_
      (fun n ↦ ae_of_all _ fun y ↦ ?_) (ae_of_all _ fun y ↦ ?_)
    · rw [integrable_indicator_iff isClosed_closure.measurableSet]
      exact integrableOn_const hK.closure.measure_ne_top
    · by_cases hy : y ∈ closure K
      · rw [indicator_of_mem hy]
        refine norm_integral_le_of_norm_le_const (ae_of_all _ fun x ↦ ?_)
        rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hφnorm n x)).trans (hC x y)
      · have hy' : ∀ x, φ n x • F x y = 0 := fun x ↦ by
          rw [hsupp x y fun h ↦ hy (subset_closure h), smul_zero]
        simp [hy', indicator_of_notMem hy]
    · 
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
        (fun n ↦ (((φ n).continuous.smul (hF.uncurry_right y)).integrable_of_hasCompactSupport
          (hφsupp n).smul_right).aestronglyMeasurable)
        (integrable_const _) (fun n ↦ ae_of_all _ fun x ↦ ?_) ?_
      · rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hφnorm n x)).trans (hC x y)
      · filter_upwards [hae] with x hx
        refine Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [hx] with n hn
        rw [hn, one_smul]
  
  exact tendsto_nhds_unique hLHS (hRHS.congr fun n ↦ (hswap n).symm)

end MeasureTheory
