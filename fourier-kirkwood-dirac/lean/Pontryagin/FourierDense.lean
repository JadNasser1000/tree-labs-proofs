module
/- Copyright (c) 2026 The pontryagin contributors. Apache License 2.0.
Modified for Lean 4.36.0. See PONTRYAGIN-NOTICE.md and LICENSE-PONTRYAGIN.txt. -/

public import Pontryagin.Spectrum
public import Pontryagin.Mathlib.StoneWeierstrassC0
public import Pontryagin.Mathlib.FiniteMeasureFubini
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal ZeroAtInfty CompactlySupported

namespace PontryaginDual

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

section CcFourierC0

def ccFourierC0 (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f) :
    C₀(PontryaginDual G, ℂ) where
  toFun := fourierTransform μ f
  continuous_toFun := continuous_fourierTransform μ (hfc.integrable_of_hasCompactSupport hfs)
  zero_at_infty' :=
    tendsto_fourierTransform_cocompact μ (hfc.integrable_of_hasCompactSupport hfs)

@[simp]
theorem coe_ccFourierC0 (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f) :
    ⇑(ccFourierC0 μ f hfc hfs) = fourierTransform μ f :=
  rfl

theorem ccFourierC0_apply (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f)
    (χ : PontryaginDual G) : ccFourierC0 μ f hfc hfs χ = fourierTransform μ f χ :=
  rfl

end CcFourierC0

section Subalgebra

def ccFourierSubalgebra : NonUnitalStarSubalgebra ℂ C₀(PontryaginDual G, ℂ) where
  carrier := {u | ∃ f : G → ℂ, ∃ (hfc : Continuous f) (hfs : HasCompactSupport f),
    u = ccFourierC0 μ f hfc hfs}
  add_mem' := by
    rintro u v ⟨f, hfc, hfs, rfl⟩ ⟨g, hgc, hgs, rfl⟩
    refine ⟨f + g, hfc.add hgc, hfs.add hgs, ?_⟩
    ext χ

    exact (congrFun (fourierTransform_add μ (hfc.integrable_of_hasCompactSupport hfs)
      (hgc.integrable_of_hasCompactSupport hgs)) χ).symm
  zero_mem' := by
    refine ⟨0, continuous_const, HasCompactSupport.zero, ?_⟩
    ext χ

    show (0 : ℂ) = fourierTransform μ (0 : G → ℂ) χ
    rw [fourierTransform_apply]
    simp
  mul_mem' := by
    rintro u v ⟨f, hfc, hfs, rfl⟩ ⟨g, hgc, hgs, rfl⟩
    refine ⟨mconv μ f g, hfc.mconv μ hfs hgc hgs, hfs.mconv μ hgs, ?_⟩
    ext χ

    exact (fourierTransform_mconv μ hfc hfs hgc hgs χ).symm
  smul_mem' := by
    rintro c u ⟨f, hfc, hfs, rfl⟩
    refine ⟨c • f, hfc.const_smul c, hfs.mono (support_const_smul_subset c f), ?_⟩
    ext χ

    exact (congrFun (fourierTransform_smul μ c f) χ).symm
  star_mem' := by
    rintro u ⟨f, hfc, hfs, rfl⟩
    refine ⟨mstar f, hfc.mstar, hfs.mstar, ?_⟩
    ext χ
    rw [ZeroAtInftyContinuousMap.star_apply]
    exact (fourierTransform_mstar μ f χ).symm

theorem mem_ccFourierSubalgebra_iff {u : C₀(PontryaginDual G, ℂ)} :
    u ∈ ccFourierSubalgebra μ ↔
      ∃ f : G → ℂ, ∃ (hfc : Continuous f) (hfs : HasCompactSupport f),
        u = ccFourierC0 μ f hfc hfs :=
  Iff.rfl

theorem ccFourierC0_mem_ccFourierSubalgebra (f : G → ℂ) (hfc : Continuous f)
    (hfs : HasCompactSupport f) : ccFourierC0 μ f hfc hfs ∈ ccFourierSubalgebra μ :=
  ⟨f, hfc, hfs, rfl⟩

theorem dense_ccFourierSubalgebra :
    Dense (ccFourierSubalgebra μ : Set C₀(PontryaginDual G, ℂ)) := by
  refine ZeroAtInftyContinuousMap.nonUnitalStarSubalgebra_dense_of_separatesPoints
    (ccFourierSubalgebra μ) (fun χ χ' hne => ?_) (fun χ => ?_)
  · obtain ⟨f, hfc, hfs, hsep⟩ := fourierTransform_separates μ hne
    exact ⟨ccFourierC0 μ f hfc hfs,
      ccFourierC0_mem_ccFourierSubalgebra μ f hfc hfs, hsep⟩
  · obtain ⟨f, hfc, hfs, hone⟩ := exists_fourierTransform_eq_one μ χ
    refine ⟨ccFourierC0 μ f hfc hfs,
      ccFourierC0_mem_ccFourierSubalgebra μ f hfc hfs, ?_⟩
    show fourierTransform μ f χ ≠ 0
    rw [hone]
    exact one_ne_zero

theorem exists_cc_fourier_close (u : C₀(PontryaginDual G, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : G → ℂ, ∃ (hfc : Continuous f) (hfs : HasCompactSupport f),
      ‖ccFourierC0 μ f hfc hfs - u‖ ≤ ε := by
  obtain ⟨v, hvA, hvu⟩ := Metric.mem_closure_iff.mp (dense_ccFourierSubalgebra μ u) ε hε
  obtain ⟨f, hfc, hfs, rfl⟩ := hvA
  refine ⟨f, hfc, hfs, ?_⟩
  rw [← dist_eq_norm, dist_comm]
  exact hvu.le

end Subalgebra

section C0Integration

variable {Y : Type*} [TopologicalSpace Y]

theorem _root_.ZeroAtInftyContinuousMap.norm_apply_le (v : C₀(Y, ℂ)) (p : Y) : ‖v p‖ ≤ ‖v‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact BoundedContinuousFunction.norm_coe_le_norm v.toBCF p

variable {mY : MeasurableSpace Y} [OpensMeasurableSpace Y]
  (σ : Measure Y) [IsFiniteMeasure σ]

theorem _root_.ZeroAtInftyContinuousMap.integrable (v : C₀(Y, ℂ)) : Integrable (⇑v) σ :=
  (integrable_const ‖v‖).mono' (map_continuous v).aestronglyMeasurable
    (Eventually.of_forall fun p => v.norm_apply_le p)

theorem _root_.MeasureTheory.continuous_integral_zeroAtInfty :
    Continuous fun v : C₀(Y, ℂ) => ∫ p, v p ∂σ := by
  refine (LipschitzWith.of_dist_le_mul (K := (σ Set.univ).toNNReal) fun v w => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm]
  calc ‖(∫ p, v p ∂σ) - ∫ p, w p ∂σ‖
      = ‖∫ p, (v p - w p) ∂σ‖ := by
        rw [integral_sub (v.integrable σ) (w.integrable σ)]
    _ ≤ ∫ _, ‖v - w‖ ∂σ := by
        refine norm_integral_le_of_norm_le (integrable_const _)
          (Eventually.of_forall fun p => ?_)

        exact (v - w).norm_apply_le p
    _ = σ.real Set.univ * ‖v - w‖ := by rw [integral_const, smul_eq_mul]
    _ = ((σ Set.univ).toNNReal : ℝ) * ‖v - w‖ := rfl

end C0Integration

section Testing

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

theorem _root_.Continuous.eq_zero_of_forall_integral_cc_eq_zero {u : X → ℂ} (hu : Continuous u)
    (ν : Measure X) [ν.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν]
    (h : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      ∫ x, f x • u x ∂ν = 0) :
    ∀ x, u x = 0 := by
  intro x₀
  by_contra hne
  have hpos : 0 < ‖u x₀‖ := norm_pos_iff.mpr hne
  
  have hVnhds : {x : X | ‖u x - u x₀‖ < ‖u x₀‖ / 2} ∈ nhds x₀ := by
    have hc : Continuous fun x => ‖u x - u x₀‖ := (hu.sub continuous_const).norm
    have h0 : Set.Iio (‖u x₀‖ / 2) ∈ nhds ((fun x => ‖u x - u x₀‖) x₀) := by
      simpa using Iio_mem_nhds (half_pos hpos)
    exact hc.continuousAt.preimage_mem_nhds h0
  obtain ⟨V, hVsub, hVopen, hVx₀⟩ := mem_nhds_iff.mp hVnhds
  
  obtain ⟨L, hLcomp, hL1, hLV⟩ :=
    exists_compact_between isCompact_singleton hVopen (singleton_subset_iff.mpr hVx₀)
  obtain ⟨g, hg1, hg0, hgs, hg01⟩ :=
    exists_continuous_one_zero_of_isCompact isCompact_singleton
      isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.mpr hL1)
  have hgnonneg : ∀ x, 0 ≤ g x := fun x => (hg01 x).1
  have hgsupp : tsupport ⇑g ⊆ {x : X | ‖u x - u x₀‖ < ‖u x₀‖ / 2} := by
    have h1 : support ⇑g ⊆ interior L := fun x hx => by
      by_contra hxL
      exact hx (hg0 hxL)
    exact ((closure_mono h1).trans
      (closure_minimal interior_subset hLcomp.isClosed)).trans (hLV.trans hVsub)
  have hgint : Integrable (⇑g) ν := g.continuous.integrable_of_hasCompactSupport hgs
  have hgpos : 0 < ∫ x, g x ∂ν :=
    integral_pos_of_integrable_nonneg_ne_zero (x := x₀) g.continuous hgint
      (fun x => (hg01 x).1) (by rw [hg1 rfl]; exact one_ne_zero)
  
  have hint1 : Integrable (fun x => g x • (u x - u x₀)) ν :=
    (g.continuous.smul (hu.sub continuous_const)).integrable_of_hasCompactSupport
      hgs.smul_right
  have hint2 : Integrable (fun x => g x • u x₀) ν := hgint.smul_const (u x₀)
  have hsplit : ∫ x, g x • u x ∂ν
      = (∫ x, g x • (u x - u x₀) ∂ν) + (∫ x, g x ∂ν) • u x₀ := by
    rw [← integral_smul_const, ← integral_add hint1 hint2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show g x • u x = g x • (u x - u x₀) + g x • u x₀
    rw [smul_sub, sub_add_cancel]
  have hzero : ∫ x, g x • u x ∂ν = 0 := h ⇑g g.continuous hgs hgnonneg
  have hsum : (∫ x, g x • (u x - u x₀) ∂ν) + (∫ x, g x ∂ν) • u x₀ = 0 := by
    rw [← hsplit]
    exact hzero
  have hneg : (∫ x, g x ∂ν) • u x₀ = -(∫ x, g x • (u x - u x₀) ∂ν) :=
    eq_neg_of_add_eq_zero_left (by rwa [add_comm] at hsum)
  
  have hbound : ‖∫ x, g x • (u x - u x₀) ∂ν‖ ≤ (∫ x, g x ∂ν) * (‖u x₀‖ / 2) := by
    have hpt : ∀ x, ‖g x • (u x - u x₀)‖ ≤ g x * (‖u x₀‖ / 2) := by
      intro x
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hgnonneg x)]
      by_cases hx : x ∈ tsupport ⇑g
      · exact mul_le_mul_of_nonneg_left (hgsupp hx).le (hgnonneg x)
      · rw [image_eq_zero_of_notMem_tsupport hx]
        simp
    refine (norm_integral_le_of_norm_le (hgint.mul_const _)
      (Eventually.of_forall hpt)).trans_eq ?_
    exact integral_mul_const _ _
  
  have hfinal : (∫ x, g x ∂ν) * ‖u x₀‖ ≤ (∫ x, g x ∂ν) * (‖u x₀‖ / 2) :=
    calc (∫ x, g x ∂ν) * ‖u x₀‖
        = ‖(∫ x, g x ∂ν) • u x₀‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hgpos.le]
      _ = ‖∫ x, g x • (u x - u x₀) ∂ν‖ := by rw [hneg, norm_neg]
      _ ≤ (∫ x, g x ∂ν) * (‖u x₀‖ / 2) := hbound
  have hcontra : ‖u x₀‖ ≤ ‖u x₀‖ / 2 := le_of_mul_le_mul_left hfinal hgpos
  linarith

end Testing

section FourierStieltjes

variable {mΓ : MeasurableSpace (PontryaginDual G)} [BorelSpace (PontryaginDual G)]

theorem integral_fourierTransform_cc (σ : Measure (PontryaginDual G)) [IsFiniteMeasure σ]
    [σ.InnerRegularCompactLTTop] {f : G → ℂ} (hfc : Continuous f)
    (hfs : HasCompactSupport f) :
    ∫ χ, fourierTransform μ f χ ∂σ = ∫ x, f x * conj (∫ χ, (χ x : ℂ) ∂σ) ∂μ := by
  obtain ⟨C, hC⟩ := hfc.bounded_above_of_compact_support hfs
  
  have heval : Continuous fun p : PontryaginDual G × G => ((p.1 p.2 : Circle) : ℂ) := by
    change Continuous fun p : (G →ₜ* Circle) × G => ((p.1 p.2 : Circle) : ℂ)
    exact continuous_induced_dom.comp continuous_eval
  have hFc : Continuous (uncurry fun (χ : PontryaginDual G) (x : G) =>
      f x * conj (χ x : ℂ)) :=
    (hfc.comp continuous_snd).mul (Complex.continuous_conj.comp heval)
  have hFb : ∀ (χ : PontryaginDual G) (x : G), ‖f x * conj (χ x : ℂ)‖ ≤ C := by
    intro χ x
    rw [norm_mul, RCLike.norm_conj, Circle.norm_coe, mul_one]
    exact hC x
  have hFsupp : ∀ (χ : PontryaginDual G) (x : G), x ∉ tsupport f →
      f x * conj (χ x : ℂ) = 0 := fun χ x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  calc ∫ χ, fourierTransform μ f χ ∂σ
      = ∫ χ, ∫ x, f x * conj (χ x : ℂ) ∂μ ∂σ := rfl
    _ = ∫ x, ∫ χ, f x * conj (χ x : ℂ) ∂σ ∂μ :=
        integral_integral_swap_of_finite_of_compactSupport hFc hFb hfs hFsupp
    _ = ∫ x, f x * conj (∫ χ, (χ x : ℂ) ∂σ) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        calc ∫ χ, f x * conj (χ x : ℂ) ∂σ
            = f x * ∫ χ, conj (χ x : ℂ) ∂σ := integral_const_mul _ _
          _ = f x * conj (∫ χ, (χ x : ℂ) ∂σ) := by rw [integral_conj]

include μ in

theorem measure_ext_of_forall_integral_char_eq
    {σ₁ σ₂ : Measure (PontryaginDual G)} [IsFiniteMeasure σ₁] [IsFiniteMeasure σ₂]
    [σ₁.Regular] [σ₂.Regular]
    (h : ∀ x : G, ∫ χ, (χ x : ℂ) ∂σ₁ = ∫ χ, (χ x : ℂ) ∂σ₂) : σ₁ = σ₂ := by
  
  have hEqOn : Set.EqOn (fun v : C₀(PontryaginDual G, ℂ) => ∫ χ, v χ ∂σ₁)
      (fun v : C₀(PontryaginDual G, ℂ) => ∫ χ, v χ ∂σ₂)
      (ccFourierSubalgebra μ : Set C₀(PontryaginDual G, ℂ)) := by
    intro v hv
    obtain ⟨f, hfc, hfs, rfl⟩ := hv
    show ∫ χ, ccFourierC0 μ f hfc hfs χ ∂σ₁ = ∫ χ, ccFourierC0 μ f hfc hfs χ ∂σ₂
    simp only [ccFourierC0_apply]
    rw [integral_fourierTransform_cc μ σ₁ hfc hfs, integral_fourierTransform_cc μ σ₂ hfc hfs]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show f x * conj (∫ χ, (χ x : ℂ) ∂σ₁) = f x * conj (∫ χ, (χ x : ℂ) ∂σ₂)
    rw [h x]
  
  have hfun : (fun v : C₀(PontryaginDual G, ℂ) => ∫ χ, v χ ∂σ₁)
      = fun v : C₀(PontryaginDual G, ℂ) => ∫ χ, v χ ∂σ₂ :=
    Continuous.ext_on (dense_ccFourierSubalgebra μ)
      (continuous_integral_zeroAtInfty σ₁) (continuous_integral_zeroAtInfty σ₂) hEqOn

  refine MeasureTheory.Measure.ext_of_integral_eq_on_compactlySupported fun γ => ?_
  have hγc : Continuous fun χ : PontryaginDual G => ((γ χ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (map_continuous γ)
  have hγs : HasCompactSupport fun χ : PontryaginDual G => ((γ χ : ℝ) : ℂ) :=
    γ.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have h2 : ∫ χ, ((γ χ : ℝ) : ℂ) ∂σ₁ = ∫ χ, ((γ χ : ℝ) : ℂ) ∂σ₂ :=
    congrFun hfun
      { toFun := fun χ => ((γ χ : ℝ) : ℂ)
        continuous_toFun := hγc
        zero_at_infty' := hγs.is_zero_at_infty }
  rw [show ∫ χ, ((γ χ : ℝ) : ℂ) ∂σ₁ = ((∫ χ, γ χ ∂σ₁ : ℝ) : ℂ) from integral_ofReal,
    show ∫ χ, ((γ χ : ℝ) : ℂ) ∂σ₂ = ((∫ χ, γ χ ∂σ₂ : ℝ) : ℂ) from integral_ofReal] at h2
  exact_mod_cast h2

end FourierStieltjes

end PontryaginDual
