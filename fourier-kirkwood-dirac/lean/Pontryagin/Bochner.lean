module
/- Copyright (c) 2026 The pontryagin contributors. Apache License 2.0.
Modified for Lean 4.36.0. See PONTRYAGIN-NOTICE.md and LICENSE-PONTRYAGIN.txt. -/

public import Pontryagin.BochnerExtension
public import Mathlib.Topology.Algebra.IsUniformGroup.Constructions

@[expose] public section
noncomputable section
open Filter Function MeasureTheory Set Topology PontryaginDual
open scoped Pointwise ComplexConjugate ComplexOrder ENNReal NNReal ZeroAtInfty CompactlySupported

namespace MeasureTheory
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
section BochnerCLM
variable {φ : G → ℂ} (hφ : IsPositiveType φ) (hφc : Continuous φ)
include hφ hφc
local instance : IsUniformAddGroup (ccFourierSubmodule μ) :=
  IsUniformInducing.isUniformAddGroup (ccFourierSubmodule μ).subtypeL (isUniformInducing_ccFourierSubtypeL μ)

theorem bochnerCLM_coe (u : ccFourierSubmodule μ) :
    bochnerCLM μ hφ hφc (u : C₀(PontryaginDual G, ℂ)) = bochnerVal μ hφ hφc u := by
  have h := ContinuousLinearMap.extend_eq (σ₁₂ := RingHom.id ℂ) (F := ℂ) (E := ccFourierSubmodule μ) (Eₗ := C₀(PontryaginDual G, ℂ)) (bochnerSubCLM μ hφ hφc) (denseRange_ccFourierSubtypeL μ)
    (isUniformInducing_ccFourierSubtypeL μ) u
  rw [Submodule.subtypeL_apply] at h
  exact h

theorem bochnerCLM_ccFourierC0 (f : G → ℂ) (hfc : Continuous f)
    (hfs : HasCompactSupport f) :
    bochnerCLM μ hφ hφc (ccFourierC0 μ f hfc hfs) = ∫ x, f x * φ x ∂μ := by
  have hmem : ccFourierC0 μ f hfc hfs ∈ ccFourierSubmodule μ := ⟨f, hfc, hfs, rfl⟩
  have h := bochnerCLM_coe μ hφ hφc ⟨ccFourierC0 μ f hfc hfs, hmem⟩
  rw [bochnerVal_eq μ hφ hφc _ hfc hfs rfl, posPairing_toLpCc μ hφ hφc f hfc hfs] at h
  exact h

theorem norm_bochnerCLM_apply_le (u : C₀(PontryaginDual G, ℂ)) :
    ‖bochnerCLM μ hφ hφc u‖ ≤ (φ 1).re * ‖u‖ := by
  refine (denseRange_ccFourierSubtypeL μ).induction_on u (isClosed_le ((bochnerCLM μ hφ hφc).continuous.norm) (continuous_const.mul continuous_norm)) ?_
  intro x
  change ‖bochnerCLM μ hφ hφc (x : C₀(PontryaginDual G, ℂ))‖ ≤ _
  rw [bochnerCLM_coe]
  exact norm_bochnerVal_le μ hφ hφc x

theorem bochnerCLM_star (u : C₀(PontryaginDual G, ℂ)) :
    bochnerCLM μ hφ hφc (star u) = conj (bochnerCLM μ hφ hφc u) := by
  have heq : (fun u : C₀(PontryaginDual G, ℂ) => bochnerCLM μ hφ hφc (star u))
      = fun u => conj (bochnerCLM μ hφ hφc u) := by
    refine Continuous.ext_on (dense_ccFourierSubalgebra μ)
      ((bochnerCLM μ hφ hφc).continuous.comp continuous_star)
      (Complex.continuous_conj.comp (bochnerCLM μ hφ hφc).continuous) ?_
    rintro u ⟨f, hfc, hfs, rfl⟩
    show bochnerCLM μ hφ hφc (star (ccFourierC0 μ f hfc hfs))
      = conj (bochnerCLM μ hφ hφc (ccFourierC0 μ f hfc hfs))
    rw [ccFourierC0_star μ hfc hfs, bochnerCLM_ccFourierC0 μ hφ hφc (mstar f) hfc.mstar
      hfs.mstar, bochnerCLM_ccFourierC0 μ hφ hφc f hfc hfs]
    calc ∫ x, mstar f x * φ x ∂μ
        = posPairing μ hφ hφc (toLpCc μ (mstar f) hfc.mstar hfs.mstar) :=
          (posPairing_toLpCc μ hφ hφc (mstar f) hfc.mstar hfs.mstar).symm
      _ = posPairing μ hφ hφc (L1star μ (toLpCc μ f hfc hfs)) := by
          rw [L1star_toLpCc]
      _ = conj (posPairing μ hφ hφc (toLpCc μ f hfc hfs)) :=
          posPairing_L1star μ hφ hφc _
      _ = conj (∫ x, f x * φ x ∂μ) := by rw [posPairing_toLpCc μ hφ hφc f hfc hfs]
  exact congrFun heq u

theorem bochnerCLM_nonneg {γ : C₀(PontryaginDual G, ℂ)} (hγ : ∀ χ, 0 ≤ γ χ) :
    0 ≤ bochnerCLM μ hφ hφc γ := by
  have hCφ0 : 0 ≤ (φ 1).re := (Complex.nonneg_iff.mp hφ.apply_one_nonneg).1
  
  have hwc : Continuous fun χ : PontryaginDual G => Real.sqrt ((γ χ).re) :=
    Real.continuous_sqrt.comp (Complex.continuous_re.comp (map_continuous γ))
  have hwz : Tendsto (fun χ : PontryaginDual G => ((Real.sqrt ((γ χ).re) : ℝ) : ℂ))
      (cocompact (PontryaginDual G)) (nhds 0) := by
    have h1 : Tendsto ⇑γ (cocompact (PontryaginDual G)) (nhds 0) := γ.zero_at_infty'
    have h2 : Tendsto (fun χ : PontryaginDual G => (γ χ).re)
        (cocompact (PontryaginDual G)) (nhds 0) := by
      simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp h1
    have h3 : Tendsto (fun χ : PontryaginDual G => Real.sqrt ((γ χ).re))
        (cocompact (PontryaginDual G)) (nhds 0) := by
      simpa [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp h2
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp h3
  set W : C₀(PontryaginDual G, ℂ) :=
    ⟨⟨fun χ => ((Real.sqrt ((γ χ).re) : ℝ) : ℂ), Complex.continuous_ofReal.comp hwc⟩,
      hwz⟩ with hWdef
  have hγW : γ = star W * W := by
    ext χ
    rw [_root_.mul_apply, ZeroAtInftyContinuousMap.star_apply]
    show γ χ = star ((Real.sqrt ((γ χ).re) : ℝ) : ℂ) * ((Real.sqrt ((γ χ).re) : ℝ) : ℂ)
    obtain ⟨h1, h2⟩ := Complex.nonneg_iff.mp (hγ χ)
    rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt h1]
    exact Complex.ext rfl (by rw [Complex.ofReal_im, ← h2])

  suffices key : ∀ ε : ℝ, 0 < ε →
      ∃ w : ℂ, 0 ≤ w ∧ ‖bochnerCLM μ hφ hφc γ - w‖ ≤ ε by
    have hz : bochnerCLM μ hφ hφc γ ∈ closure (Set.Ici (0 : ℂ)) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨w, hw0, hwd⟩ := key (ε / 2) (half_pos hε)
      exact ⟨w, hw0, lt_of_le_of_lt (by rwa [dist_eq_norm]) (half_lt_self hε)⟩
    simpa using isClosed_Ici.closure_subset hz
  intro ε hε
  have hMW1 : (0 : ℝ) < 2 * ‖W‖ + 1 := by positivity
  have hden : (0 : ℝ) < ((φ 1).re + 1) * (2 * ‖W‖ + 1) := by positivity
  set δ : ℝ := min 1 (ε / (((φ 1).re + 1) * (2 * ‖W‖ + 1))) with hδdef
  have hδpos : 0 < δ := lt_min one_pos (div_pos hε hden)
  obtain ⟨f, hfc, hfs, hfd⟩ := exists_cc_fourier_close μ W hδpos
  set u : C₀(PontryaginDual G, ℂ) := ccFourierC0 μ f hfc hfs with hudef
  
  have huW : ‖u - W‖ ≤ δ := hfd
  have hu_norm : ‖u‖ ≤ ‖W‖ + δ := by
    calc ‖u‖ = ‖(u - W) + W‖ := by rw [sub_add_cancel]
      _ ≤ ‖u - W‖ + ‖W‖ := norm_add_le _ _
      _ ≤ ‖W‖ + δ := by linarith
  have hclose : ‖star u * u - γ‖ ≤ δ * (2 * ‖W‖ + 1) := by
    rw [hγW]
    have hdecomp : star u * u - star W * W
        = star u * (u - W) + (star u - star W) * W := by
      rw [mul_sub, sub_mul]
      abel
    calc ‖star u * u - star W * W‖
        = ‖star u * (u - W) + (star u - star W) * W‖ := by rw [hdecomp]
      _ ≤ ‖star u * (u - W)‖ + ‖(star u - star W) * W‖ := norm_add_le _ _
      _ ≤ ‖star u‖ * ‖u - W‖ + ‖star u - star W‖ * ‖W‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = ‖u‖ * ‖u - W‖ + ‖u - W‖ * ‖W‖ := by
          rw [← star_sub u W, norm_star u, norm_star (u-W)]
      _ ≤ (‖W‖ + δ) * δ + δ * ‖W‖ := by
          have h1 : ‖u‖ * ‖u - W‖ ≤ (‖W‖ + δ) * δ :=
            mul_le_mul hu_norm huW (norm_nonneg _) (by positivity)
          have h2 : ‖u - W‖ * ‖W‖ ≤ δ * ‖W‖ :=
            mul_le_mul_of_nonneg_right huW (norm_nonneg _)
          linarith
      _ ≤ δ * (2 * ‖W‖ + 1) := by
          have hδ1 : δ ≤ 1 := min_le_left _ _
          nlinarith [hδpos.le, norm_nonneg W]
  
  refine ⟨bochnerCLM μ hφ hφc (star u * u), ?_, ?_⟩
  · have hmul : star u * u = ccFourierC0 μ (mconv μ (mstar f) f)
        ((hfc.mstar).mconv μ hfs.mstar hfc hfs) (hfs.mstar.mconv μ hfs) := by
      ext χ
      rw [_root_.mul_apply, ZeroAtInftyContinuousMap.star_apply]
      show star (fourierTransform μ f χ) * fourierTransform μ f χ
        = fourierTransform μ (mconv μ (mstar f) f) χ
      rw [fourierTransform_mconv μ hfc.mstar hfs.mstar hfc hfs χ,
        fourierTransform_mstar μ f χ]
      rfl
    rw [hmul, bochnerCLM_ccFourierC0 μ hφ hφc (mconv μ (mstar f) f) _ _]
    exact hφ.integral_mconv_mstar_mul_nonneg μ hφc hfc hfs
  · rw [← map_sub]
    refine (norm_bochnerCLM_apply_le μ hφ hφc _).trans ?_
    have h1 : ‖γ - star u * u‖ ≤ δ * (2 * ‖W‖ + 1) := by
      rw [norm_sub_rev]
      exact hclose
    have hδle : δ ≤ ε / (((φ 1).re + 1) * (2 * ‖W‖ + 1)) := min_le_right _ _
    calc (φ 1).re * ‖γ - star u * u‖
        ≤ (φ 1).re * (δ * (2 * ‖W‖ + 1)) := mul_le_mul_of_nonneg_left h1 hCφ0
      _ ≤ ((φ 1).re + 1) * (δ * (2 * ‖W‖ + 1)) := by
          have := mul_nonneg hδpos.le hMW1.le
          nlinarith
      _ = (((φ 1).re + 1) * (2 * ‖W‖ + 1)) * δ := by ring
      _ ≤ (((φ 1).re + 1) * (2 * ‖W‖ + 1))
            * (ε / (((φ 1).re + 1) * (2 * ‖W‖ + 1))) :=
          mul_le_mul_of_nonneg_left hδle hden.le
      _ = ε := mul_div_cancel₀ ε hden.ne'

end BochnerCLM

section DualMeasure

variable {mΓ : MeasurableSpace (PontryaginDual G)} [BorelSpace (PontryaginDual G)]

theorem continuous_integral_char (σ : Measure (PontryaginDual G)) [IsFiniteMeasure σ]
    [σ.InnerRegularCompactLTTop] :
    Continuous fun x : G => ∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ := by
  have hcont : ∀ z : G, Continuous fun χ : PontryaginDual G => (χ z : ℂ) := fun z => by
    refine continuous_subtype_val.comp ?_
    change Continuous fun χ : G →ₜ* Circle => χ z
    exact continuous_eval_const z
  have hint : ∀ z : G, Integrable (fun χ : PontryaginDual G => (χ z : ℂ)) σ := fun z =>
    (integrable_const (1 : ℝ)).mono' (hcont z).aestronglyMeasurable
      (Eventually.of_forall fun χ => by simp)
  rw [continuous_iff_continuousAt]
  intro x₀
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  set M : ℝ := σ.real Set.univ with hMdef
  have hM0 : 0 ≤ M := measureReal_nonneg
  
  obtain ⟨Q, -, hQcomp, hQlt⟩ := MeasurableSet.univ.exists_isCompact_lt_add
    (μ := σ) (measure_ne_top σ _) (by positivity : ENNReal.ofReal (ε / 8) ≠ 0)
  have hQc : σ Qᶜ ≤ ENNReal.ofReal (ε / 8) := by
    rw [measure_compl hQcomp.measurableSet (measure_ne_top σ Q)]
    rw [tsub_le_iff_right, add_comm]
    exact hQlt.le
  have hQcreal : σ.real Qᶜ ≤ ε / 8 := ENNReal.toReal_le_of_le_ofReal (by positivity) hQc
  
  obtain ⟨W, hW, hWsmall⟩ := hQcomp.exists_nhds_one_forall_norm_char_sub_one_le
    (ε := ε / (4 * (M + 1))) (by positivity)
  
  have hnhds : {x : G | x * x₀⁻¹ ∈ W} ∈ nhds x₀ := by
    have hc : Continuous fun x : G => x * x₀⁻¹ := continuous_id.mul continuous_const
    have h1 : W ∈ nhds ((fun x : G => x * x₀⁻¹) x₀) := by
      rwa [show (fun x : G => x * x₀⁻¹) x₀ = 1 from mul_inv_cancel x₀]
    exact hc.continuousAt.preimage_mem_nhds h1
  filter_upwards [hnhds] with x hx
  rw [dist_eq_norm]
  show ‖(∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ) - ∫ χ : PontryaginDual G, (χ x₀ : ℂ) ∂σ‖ < ε
  have hsub : (∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ) - ∫ χ : PontryaginDual G, (χ x₀ : ℂ) ∂σ
      = ∫ χ : PontryaginDual G, ((χ x : ℂ) - (χ x₀ : ℂ)) ∂σ :=
    (integral_sub (hint x) (hint x₀)).symm
  have hsplit : ∫ χ : PontryaginDual G, ((χ x : ℂ) - (χ x₀ : ℂ)) ∂σ
      = (∫ χ in Q, ((χ x : ℂ) - (χ x₀ : ℂ)) ∂σ)
        + ∫ χ in Qᶜ, ((χ x : ℂ) - (χ x₀ : ℂ)) ∂σ :=
    (integral_add_compl hQcomp.measurableSet ((hint x).sub (hint x₀))).symm
  
  have hptQ : ∀ χ ∈ Q, ‖(χ x : ℂ) - (χ x₀ : ℂ)‖ ≤ ε / (4 * (M + 1)) := by
    intro χ hχ
    have h1 : (χ x : ℂ) = (χ (x * x₀⁻¹) : ℂ) * (χ x₀ : ℂ) := by
      rw [← Circle.coe_mul, ← _root_.map_mul, inv_mul_cancel_right]
    calc ‖(χ x : ℂ) - (χ x₀ : ℂ)‖
        = ‖((χ (x * x₀⁻¹) : ℂ) - 1) * (χ x₀ : ℂ)‖ := by
          rw [h1, sub_mul, one_mul]
      _ = ‖(χ (x * x₀⁻¹) : ℂ) - 1‖ := by rw [norm_mul, Circle.norm_coe, mul_one]
      _ ≤ ε / (4 * (M + 1)) := hWsmall χ hχ _ hx
  have hQbound : ‖∫ χ in Q, ((χ x : ℂ) - (χ x₀ : ℂ)) ∂σ‖ ≤ ε / (4 * (M + 1)) * σ.real Q :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top σ Q) hptQ
  
  have hptQc : ∀ χ ∈ Qᶜ, ‖(χ x : ℂ) - (χ x₀ : ℂ)‖ ≤ 2 := by
    intro χ _
    calc ‖(χ x : ℂ) - (χ x₀ : ℂ)‖
        ≤ ‖(χ x : ℂ)‖ + ‖(χ x₀ : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [Circle.norm_coe, Circle.norm_coe]; norm_num
  have hQcbound : ‖∫ χ in Qᶜ, ((χ x : ℂ) - (χ x₀ : ℂ)) ∂σ‖ ≤ 2 * σ.real Qᶜ :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top σ Qᶜ) hptQc
  
  have hQreal : σ.real Q ≤ M := measureReal_mono (Set.subset_univ Q) (measure_ne_top σ _)
  have hfrac : ε / (4 * (M + 1)) * σ.real Q ≤ ε / 4 := by
    have h1 : ε / (4 * (M + 1)) * σ.real Q ≤ ε / (4 * (M + 1)) * (M + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc ε / (4 * (M + 1)) * σ.real Q
        ≤ ε / (4 * (M + 1)) * (M + 1) := h1
      _ = ε / 4 := by field_simp
  calc ‖(∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ) - ∫ χ : PontryaginDual G, (χ x₀ : ℂ) ∂σ‖
      = ‖(∫ χ in Q, ((χ x : ℂ) - (χ x₀ : ℂ)) ∂σ)
          + ∫ χ in Qᶜ, ((χ x : ℂ) - (χ x₀ : ℂ)) ∂σ‖ := by rw [hsub, hsplit]
    _ ≤ ‖∫ χ in Q, ((χ x : ℂ) - (χ x₀ : ℂ)) ∂σ‖
          + ‖∫ χ in Qᶜ, ((χ x : ℂ) - (χ x₀ : ℂ)) ∂σ‖ := norm_add_le _ _
    _ ≤ ε / (4 * (M + 1)) * σ.real Q + 2 * σ.real Qᶜ := add_le_add hQbound hQcbound
    _ ≤ ε / 4 + 2 * (ε / 8) := by
        refine add_le_add hfrac ?_
        linarith
    _ < ε := by linarith

def bochnerRealC0 (γ : C_c(PontryaginDual G, ℝ)) : C₀(PontryaginDual G, ℂ) where
  toFun := fun χ => ((γ χ : ℝ) : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp (map_continuous γ)
  zero_at_infty' :=
    (γ.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero).is_zero_at_infty

@[simp]
theorem bochnerRealC0_apply (γ : C_c(PontryaginDual G, ℝ)) (χ : PontryaginDual G) :
    bochnerRealC0 γ χ = ((γ χ : ℝ) : ℂ) := rfl

theorem bochnerRealC0_add (γ δ : C_c(PontryaginDual G, ℝ)) :
    bochnerRealC0 (γ + δ) = bochnerRealC0 γ + bochnerRealC0 δ := by
  ext χ
  rw [_root_.add_apply, bochnerRealC0_apply, bochnerRealC0_apply,
    bochnerRealC0_apply, CompactlySupportedContinuousMap.add_apply]
  push_cast
  ring

theorem bochnerRealC0_smul (c : ℝ) (γ : C_c(PontryaginDual G, ℝ)) :
    bochnerRealC0 (c • γ) = (c : ℂ) • bochnerRealC0 γ := by
  ext χ
  rw [_root_.smul_apply, bochnerRealC0_apply, bochnerRealC0_apply,
    CompactlySupportedContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul]
  push_cast
  ring

variable {φ : G → ℂ} (hφ : IsPositiveType φ) (hφc : Continuous φ)

def bochnerLambda : C_c(PontryaginDual G, ℝ) →ₚ[ℝ] ℝ where
  toFun := fun γ => (bochnerCLM μ hφ hφc (bochnerRealC0 γ)).re
  map_add' := fun γ δ => by
    rw [bochnerRealC0_add, map_add, Complex.add_re]
  map_smul' := fun c γ => by
    rw [bochnerRealC0_smul, map_smul, RingHom.id_apply, smul_eq_mul, smul_eq_mul,
      Complex.re_ofReal_mul]
  monotone' := fun γ δ hγδ => by
    have hpt : ∀ χ, 0 ≤ (bochnerRealC0 δ - bochnerRealC0 γ) χ := by
      intro χ
      rw [_root_.sub_apply, bochnerRealC0_apply, bochnerRealC0_apply,
        ← Complex.ofReal_sub, Complex.zero_le_real]
      exact sub_nonneg.mpr (hγδ χ)
    have h0 := bochnerCLM_nonneg μ hφ hφc hpt
    rw [map_sub] at h0
    have h1 := (Complex.nonneg_iff.mp h0).1
    rw [Complex.sub_re] at h1
    show (bochnerCLM μ hφ hφc (bochnerRealC0 γ)).re ≤ (bochnerCLM μ hφ hφc (bochnerRealC0 δ)).re
    linarith

def bochnerMeasure0 : Measure (PontryaginDual G) :=
  RealRMK.rieszMeasure (bochnerLambda μ hφ hφc)

theorem bochnerMeasure0_regular : (bochnerMeasure0 μ hφ hφc).Regular :=
  RealRMK.regular_rieszMeasure _

theorem bochnerMeasure0_isFiniteMeasure : IsFiniteMeasure (bochnerMeasure0 μ hφ hφc) := by
  have hCφ0 : 0 ≤ (φ 1).re := (Complex.nonneg_iff.mp hφ.apply_one_nonneg).1
  let hreg : (bochnerMeasure0 μ hφ hφc).Regular := bochnerMeasure0_regular μ hφ hφc
  
  have key : ∀ K : Set (PontryaginDual G), IsCompact K →
      bochnerMeasure0 μ hφ hφc K ≤ ENNReal.ofReal (φ 1).re := by
    intro K hK
    obtain ⟨g, hg1, -, hgs, hg01⟩ :=
      exists_continuous_one_zero_of_isCompact hK isClosed_empty (Set.disjoint_empty K)
    set gc : C_c(PontryaginDual G, ℝ) := ⟨(g : C(PontryaginDual G, ℝ)), hgs⟩ with hgcdef
    have h1 : bochnerMeasure0 μ hφ hφc K ≤ ENNReal.ofReal (bochnerLambda μ hφ hφc gc) :=
      RealRMK.rieszMeasure_le_of_eq_one _ (fun χ => (hg01 χ).1) hK fun χ hχ => hg1 hχ
    have h2 : bochnerLambda μ hφ hφc gc ≤ (φ 1).re := by
      have h3 : ‖bochnerRealC0 gc‖ ≤ 1 := by
        rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun χ => ?_
        show ‖((g χ : ℝ) : ℂ)‖ ≤ 1
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [(hg01 χ).1], (hg01 χ).2⟩
      calc bochnerLambda μ hφ hφc gc
          = (bochnerCLM μ hφ hφc (bochnerRealC0 gc)).re := rfl
        _ ≤ ‖bochnerCLM μ hφ hφc (bochnerRealC0 gc)‖ :=
            (le_abs_self _).trans (Complex.abs_re_le_norm _)
        _ ≤ (φ 1).re * ‖bochnerRealC0 gc‖ := norm_bochnerCLM_apply_le μ hφ hφc _
        _ ≤ (φ 1).re * 1 := mul_le_mul_of_nonneg_left h3 hCφ0
        _ = (φ 1).re := mul_one _
    exact h1.trans (ENNReal.ofReal_le_ofReal h2)
  
  have huniv : bochnerMeasure0 μ hφ hφc Set.univ ≤ ENNReal.ofReal (φ 1).re := by
    by_contra hcon
    push Not at hcon
    obtain ⟨K, -, hKcomp, hKlt⟩ := isOpen_univ.exists_lt_isCompact hcon
    exact absurd (key K hKcomp) (not_le.mpr hKlt)
  exact ⟨lt_of_le_of_lt huniv ENNReal.ofReal_lt_top⟩

theorem bochnerCLM_realCc (γ : C_c(PontryaginDual G, ℝ)) :
    bochnerCLM μ hφ hφc (bochnerRealC0 γ)
      = ((∫ χ, γ χ ∂(bochnerMeasure0 μ hφ hφc) : ℝ) : ℂ) := by
  have hstar : star (bochnerRealC0 γ) = bochnerRealC0 γ := by
    ext χ
    rw [ZeroAtInftyContinuousMap.star_apply]
    show star ((γ χ : ℝ) : ℂ) = ((γ χ : ℝ) : ℂ)
    rw [RCLike.star_def]
    exact Complex.conj_ofReal _
  have hconj := bochnerCLM_star μ hφ hφc (bochnerRealC0 γ)
  rw [hstar] at hconj
  have him : (bochnerCLM μ hφ hφc (bochnerRealC0 γ)).im = 0 :=
    Complex.conj_eq_iff_im.mp hconj.symm
  have hre : (bochnerCLM μ hφ hφc (bochnerRealC0 γ)).re
      = ∫ χ, γ χ ∂(bochnerMeasure0 μ hφ hφc) :=
    (RealRMK.integral_rieszMeasure (bochnerLambda μ hφ hφc) γ).symm
  refine Complex.ext ?_ ?_
  · rw [hre, Complex.ofReal_re]
  · rw [him, Complex.ofReal_im]

theorem bochnerCLM_eq_integral (u : C₀(PontryaginDual G, ℂ)) :
    bochnerCLM μ hφ hφc u = ∫ χ, u χ ∂(bochnerMeasure0 μ hφ hφc) := by
  let hfin : IsFiniteMeasure (bochnerMeasure0 μ hφ hφc) :=
    bochnerMeasure0_isFiniteMeasure μ hφ hφc
  
  have hdense : Dense {v : C₀(PontryaginDual G, ℂ) | HasCompactSupport ⇑v} := by
    rw [Metric.dense_iff]
    intro v r hr
    obtain ⟨w, hws, hwd⟩ :=
      ZeroAtInftyContinuousMap.exists_hasCompactSupport_norm_sub_le v (half_pos hr)
    refine ⟨w, Metric.mem_ball.mpr ?_, hws⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt hwd (half_lt_self hr)
  have hfun : (fun v : C₀(PontryaginDual G, ℂ) => bochnerCLM μ hφ hφc v)
      = fun v : C₀(PontryaginDual G, ℂ) => ∫ χ, v χ ∂(bochnerMeasure0 μ hφ hφc) := by
    refine Continuous.ext_on hdense (bochnerCLM μ hφ hφc).continuous
      (continuous_integral_zeroAtInfty (bochnerMeasure0 μ hφ hφc)) ?_
    intro v hv
    show bochnerCLM μ hφ hφc v = ∫ χ, v χ ∂(bochnerMeasure0 μ hφ hφc)
    
    set γre : C_c(PontryaginDual G, ℝ) :=
      ⟨⟨fun χ => (v χ).re, Complex.continuous_re.comp (map_continuous v)⟩,
        hv.comp_left (g := Complex.re) Complex.zero_re⟩ with hγredef
    set γim : C_c(PontryaginDual G, ℝ) :=
      ⟨⟨fun χ => (v χ).im, Complex.continuous_im.comp (map_continuous v)⟩,
        hv.comp_left (g := Complex.im) Complex.zero_im⟩ with hγimdef
    have hsplit : v = bochnerRealC0 γre + Complex.I • bochnerRealC0 γim := by
      ext χ
      rw [_root_.add_apply, _root_.smul_apply,
        bochnerRealC0_apply, bochnerRealC0_apply]
      show v χ = (((v χ).re : ℝ) : ℂ) + Complex.I • (((v χ).im : ℝ) : ℂ)
      rw [smul_eq_mul, mul_comm]
      exact (Complex.re_add_im (v χ)).symm
    have hint1 : Integrable (⇑(bochnerRealC0 γre)) (bochnerMeasure0 μ hφ hφc) :=
      (bochnerRealC0 γre).integrable _
    have hint2 : Integrable (⇑(bochnerRealC0 γim)) (bochnerMeasure0 μ hφ hφc) :=
      (bochnerRealC0 γim).integrable _
    have hR : ∫ χ, (bochnerRealC0 γre + Complex.I • bochnerRealC0 γim) χ
          ∂(bochnerMeasure0 μ hφ hφc)
        = (∫ χ, ((γre χ : ℝ) : ℂ) ∂(bochnerMeasure0 μ hφ hφc))
          + Complex.I * ∫ χ, ((γim χ : ℝ) : ℂ) ∂(bochnerMeasure0 μ hφ hφc) := by
      calc ∫ χ, (bochnerRealC0 γre + Complex.I • bochnerRealC0 γim) χ
            ∂(bochnerMeasure0 μ hφ hφc)
          = ∫ χ, (bochnerRealC0 γre χ + Complex.I * bochnerRealC0 γim χ)
              ∂(bochnerMeasure0 μ hφ hφc) := by
            refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
            rw [_root_.add_apply, _root_.smul_apply,
              smul_eq_mul]
        _ = (∫ χ, bochnerRealC0 γre χ ∂(bochnerMeasure0 μ hφ hφc))
              + ∫ χ, Complex.I * bochnerRealC0 γim χ ∂(bochnerMeasure0 μ hφ hφc) :=
            integral_add hint1 (hint2.const_mul _)
        _ = (∫ χ, ((γre χ : ℝ) : ℂ) ∂(bochnerMeasure0 μ hφ hφc))
              + Complex.I * ∫ χ, ((γim χ : ℝ) : ℂ) ∂(bochnerMeasure0 μ hφ hφc) := by
            rw [integral_const_mul]
            rfl
    rw [hsplit, map_add, map_smul, bochnerCLM_realCc μ hφ hφc γre,
      bochnerCLM_realCc μ hφ hφc γim, hR,
      show ∫ χ, ((γre χ : ℝ) : ℂ) ∂(bochnerMeasure0 μ hφ hφc)
        = ((∫ χ, γre χ ∂(bochnerMeasure0 μ hφ hφc) : ℝ) : ℂ) from integral_ofReal,
      show ∫ χ, ((γim χ : ℝ) : ℂ) ∂(bochnerMeasure0 μ hφ hφc)
        = ((∫ χ, γim χ ∂(bochnerMeasure0 μ hφ hφc) : ℝ) : ℂ) from integral_ofReal,
      smul_eq_mul]
  exact congrFun hfun u

end DualMeasure

section MainTheorem

variable {mΓ : MeasurableSpace (PontryaginDual G)} [BorelSpace (PontryaginDual G)]
variable {φ : G → ℂ}

include μ in

theorem _root_.IsPositiveType.exists_bochner_measure (hφ : IsPositiveType φ) (hφc : Continuous φ) :
    ∃ σ : Measure (PontryaginDual G), IsFiniteMeasure σ ∧ σ.Regular ∧
      ∀ x : G, φ x = ∫ χ, (χ x : ℂ) ∂σ := by
  set σ₀ : Measure (PontryaginDual G) := bochnerMeasure0 μ hφ hφc with hσ₀def
  let : IsFiniteMeasure σ₀ := bochnerMeasure0_isFiniteMeasure μ hφ hφc
  let : σ₀.Regular := bochnerMeasure0_regular μ hφ hφc
  have hψc : Continuous fun x : G => ∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ₀ :=
    continuous_integral_char σ₀
  
  have hkey : ∀ (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f),
      ∫ x, f x * φ x ∂μ
        = ∫ x, f x * conj (∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ₀) ∂μ := by
    intro f hfc hfs
    calc ∫ x, f x * φ x ∂μ
        = posPairing μ hφ hφc (toLpCc μ f hfc hfs) :=
          (posPairing_toLpCc μ hφ hφc f hfc hfs).symm
      _ = bochnerCLM μ hφ hφc (ccFourierC0 μ f hfc hfs) := by
          rw [bochnerCLM_ccFourierC0 μ hφ hφc f hfc hfs,
            posPairing_toLpCc μ hφ hφc f hfc hfs]
      _ = ∫ χ, ccFourierC0 μ f hfc hfs χ ∂σ₀ := bochnerCLM_eq_integral μ hφ hφc _
      _ = ∫ χ, fourierTransform μ f χ ∂σ₀ := rfl
      _ = ∫ x, f x * conj (∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ₀) ∂μ :=
          integral_fourierTransform_cc μ σ₀ hfc hfs
  
  have huc : Continuous fun x : G =>
      φ x - conj (∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ₀) :=
    hφc.sub (Complex.continuous_conj.comp hψc)
  have hvanish := huc.eq_zero_of_forall_integral_cc_eq_zero μ ?_
  swap
  · intro f hfc hfs hf0
    have hfcℂ : Continuous fun x : G => ((f x : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp hfc
    have hfsℂ : HasCompactSupport fun x : G => ((f x : ℝ) : ℂ) :=
      hfs.comp_left Complex.ofReal_zero
    have h1 := hkey (fun x => ((f x : ℝ) : ℂ)) hfcℂ hfsℂ
    have hint1 : Integrable (fun x => ((f x : ℝ) : ℂ) * φ x) μ :=
      (hfcℂ.mul hφc).integrable_of_hasCompactSupport hfsℂ.mul_right
    have hint2 : Integrable (fun x => ((f x : ℝ) : ℂ)
        * conj (∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ₀)) μ :=
      (hfcℂ.mul (Complex.continuous_conj.comp hψc)).integrable_of_hasCompactSupport
        hfsℂ.mul_right
    calc ∫ x, f x • (φ x - conj (∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ₀)) ∂μ
        = ∫ x, (((f x : ℝ) : ℂ) * φ x
            - ((f x : ℝ) : ℂ) * conj (∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ₀)) ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          show f x • (φ x - conj (∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ₀)) = _
          rw [Complex.real_smul, mul_sub]
      _ = (∫ x, ((f x : ℝ) : ℂ) * φ x ∂μ)
            - ∫ x, ((f x : ℝ) : ℂ) * conj (∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ₀) ∂μ :=
          integral_sub hint1 hint2
      _ = 0 := by rw [h1, sub_self]
  have hrep0 : ∀ x : G, φ x = conj (∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ₀) := fun x =>
    sub_eq_zero.mp (hvanish x)
  
  set e : PontryaginDual G ≃ᵐ PontryaginDual G :=
    (Homeomorph.inv (PontryaginDual G)).toMeasurableEquiv with hedef
  refine ⟨σ₀.map e, Measure.isFiniteMeasure_map σ₀ e, ?_, ?_⟩
  · 
    have hcoe : (⇑e : PontryaginDual G → PontryaginDual G)
        = ⇑(Homeomorph.inv (PontryaginDual G)) :=
      Homeomorph.toMeasurableEquiv_coe _
    rw [show σ₀.map ⇑e = σ₀.map ⇑(Homeomorph.inv (PontryaginDual G)) by rw [hcoe]]
    exact Measure.Regular.map (Homeomorph.inv (PontryaginDual G))
  · intro x
    rw [hrep0 x]
    calc conj (∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ₀)
        = ∫ χ : PontryaginDual G, conj ((χ x : Circle) : ℂ) ∂σ₀ := integral_conj.symm
      _ = ∫ χ : PontryaginDual G, ((e χ) x : ℂ) ∂σ₀ := by
          refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
          show conj ((χ x : Circle) : ℂ) = (((e χ) x : Circle) : ℂ)
          rw [← Circle.coe_inv_eq_conj]
          rfl
      _ = ∫ χ, (χ x : ℂ) ∂(σ₀.map e) :=
          (MeasureTheory.integral_map_equiv e fun χ : PontryaginDual G =>
            ((χ x : Circle) : ℂ)).symm

include μ in

theorem _root_.IsPositiveType.bochner_measure_unique (hφ : IsPositiveType φ)
    {σ σ' : Measure (PontryaginDual G)} [IsFiniteMeasure σ] [IsFiniteMeasure σ']
    [σ.Regular] [σ'.Regular]
    (h : ∀ x : G, φ x = ∫ χ, (χ x : ℂ) ∂σ) (h' : ∀ x : G, φ x = ∫ χ, (χ x : ℂ) ∂σ') :
    σ = σ' :=
  measure_ext_of_forall_integral_char_eq μ fun x => (h x).symm.trans (h' x)

theorem _root_.IsPositiveType.bochner_measure_mass (hφ : IsPositiveType φ)
    {σ : Measure (PontryaginDual G)} [IsFiniteMeasure σ]
    (h : ∀ x : G, φ x = ∫ χ, (χ x : ℂ) ∂σ) :
    φ 1 = ((σ.real Set.univ : ℝ) : ℂ) := by
  rw [h 1]
  calc ∫ χ : PontryaginDual G, ((χ (1 : G) : Circle) : ℂ) ∂σ
      = ∫ _χ : PontryaginDual G, (1 : ℂ) ∂σ := by
        refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
        show ((χ (1 : G) : Circle) : ℂ) = 1
        rw [_root_.map_one, Circle.coe_one]
    _ = ((σ.real Set.univ : ℝ) : ℂ) := by
        rw [integral_const, Complex.real_smul, mul_one]

end MainTheorem

end MeasureTheory
