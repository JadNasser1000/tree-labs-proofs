module
/- Copyright (c) 2026 The pontryagin contributors. Apache License 2.0.
Modified for Lean 4.36.0. See PONTRYAGIN-NOTICE.md and LICENSE-PONTRYAGIN.txt. -/

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section

noncomputable section

open Function MeasureTheory Set Topology
open scoped ENNReal Pointwise

namespace MeasureTheory

section MtranslateCore

variable {G : Type*} [CommGroup G] {E : Type*}

def mtranslate (a : G) (f : G → E) : G → E := fun x ↦ f (a⁻¹ * x)

@[simp]
theorem mtranslate_apply (a : G) (f : G → E) (x : G) : mtranslate a f x = f (a⁻¹ * x) := rfl

@[simp]
theorem mtranslate_one (f : G → E) : mtranslate (1 : G) f = f := by
  funext x
  simp [mtranslate]

theorem mtranslate_mtranslate (a b : G) (f : G → E) :
    mtranslate a (mtranslate b f) = mtranslate (a * b) f := by
  funext x
  simp [mtranslate, mul_assoc]

theorem support_mtranslate [Zero E] (a : G) (f : G → E) :
    support (mtranslate a f) = a • support f := by
  ext x
  simp only [mem_support, mtranslate_apply, mem_smul_set_iff_inv_smul_mem, smul_eq_mul]

end MtranslateCore

section MtranslateTopology

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] {E : Type*}

theorem _root_.Continuous.mtranslate [TopologicalSpace E] {f : G → E} (hf : Continuous f) (a : G) :
    Continuous (mtranslate a f) :=
  hf.comp (continuous_const_mul a⁻¹)

theorem tsupport_mtranslate [Zero E] (a : G) (f : G → E) :
    tsupport (mtranslate a f) = a • tsupport f :=
  (congrArg closure (support_mtranslate a f)).trans (closure_smul a (support f))

theorem _root_.HasCompactSupport.mtranslate [Zero E] {f : G → E} (hf : HasCompactSupport f)
    (a : G) :
    HasCompactSupport (mtranslate a f) := by
  have h := IsCompact.smul a hf
  rwa [← tsupport_mtranslate] at h

end MtranslateTopology

section Bump

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]

theorem exists_normalized_bump (U : Set G) (hU : U ∈ nhds (1 : G)) :
    ∃ h : G → ℝ, Continuous h ∧ HasCompactSupport h ∧ (∀ x, 0 ≤ h x) ∧
      tsupport h ⊆ U ∧ ∫ x, h x ∂μ = 1 := by
  
  obtain ⟨V, hVU, hVopen, hV1⟩ := mem_nhds_iff.mp hU
  obtain ⟨L, hLcomp, hL1, hLV⟩ :=
    exists_compact_between isCompact_singleton hVopen (singleton_subset_iff.mpr hV1)
  
  obtain ⟨u, hu1, hu0, hucomp, hu01⟩ :=
    exists_continuous_one_zero_of_isCompact isCompact_singleton
      isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.mpr hL1)
  have husupp : tsupport u ⊆ U := by
    have h1 : support u ⊆ interior L := fun x hx ↦ by
      by_contra hxL
      exact hx (hu0 hxL)
    exact ((closure_mono h1).trans
      (closure_minimal interior_subset hLcomp.isClosed)).trans (hLV.trans hVU)
  have hu_int : Integrable (⇑u) μ := u.continuous.integrable_of_hasCompactSupport hucomp
  have hu_one : (u : G → ℝ) 1 = 1 := hu1 rfl
  have hpos : 0 < ∫ x, u x ∂μ :=
    integral_pos_of_integrable_nonneg_ne_zero (x := 1) u.continuous hu_int
      (fun x ↦ (hu01 x).1) (by rw [hu_one]; exact one_ne_zero)
  refine ⟨fun x ↦ (∫ y, u y ∂μ)⁻¹ * u x, continuous_const.mul u.continuous, hucomp.mul_left,
    fun x ↦ mul_nonneg (inv_nonneg.mpr hpos.le) (hu01 x).1, ?_, ?_⟩
  · refine (closure_mono fun x hx ↦ ?_).trans husupp
    simp only [mem_support] at hx ⊢
    exact fun h0 ↦ hx (by rw [h0, mul_zero])
  · rw [integral_const_mul]
    exact inv_mul_cancel₀ hpos.ne'

end Bump

section MtranslateIntegral

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  {E : Type*} [NormedAddCommGroup E]

theorem eLpNorm_mtranslate {p : ℝ≥0∞} {f : G → E} (hf : AEStronglyMeasurable f μ) (a : G) :
    eLpNorm (mtranslate a f) p μ = eLpNorm f p μ :=
  eLpNorm_comp_measurePreserving hf (measurePreserving_mul_left μ a⁻¹)

theorem MemLp.mtranslate {p : ℝ≥0∞} {f : G → E} (hf : MemLp f p μ) (a : G) :
    MemLp (mtranslate a f) p μ :=
  hf.comp_measurePreserving (measurePreserving_mul_left μ a⁻¹)

theorem integral_mtranslate [NormedSpace ℝ E] (a : G) (f : G → E) :
    ∫ x, mtranslate a f x ∂μ = ∫ x, f x ∂μ :=
  integral_mul_left_eq_self f a⁻¹

end MtranslateIntegral

section TranslateLp

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

def translateLp (a : G) : Lp ℂ p μ →ₗᵢ[ℂ] Lp ℂ p μ where
  toLinearMap :=
    { toFun := Lp.compMeasurePreserving (fun x ↦ a⁻¹ * x) (measurePreserving_mul_left μ a⁻¹)
      map_add' := fun f g ↦ map_add _ f g
      map_smul' := fun c f ↦ by
        refine Lp.ext ?_
        have h3 := (measurePreserving_mul_left μ a⁻¹).quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_smul c f)
        filter_upwards [Lp.coeFn_compMeasurePreserving (c • f)
            (measurePreserving_mul_left μ a⁻¹),
          Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_left μ a⁻¹), h3,
          Lp.coeFn_smul c (Lp.compMeasurePreserving (fun x ↦ a⁻¹ * x)
            (measurePreserving_mul_left μ a⁻¹) f)] with x hx1 hx2 hx3 hx4
        simp only [RingHom.id_apply]
        rw [hx1, hx3, hx4]
        simp only [Function.comp_apply, Pi.smul_apply, hx2] }
  norm_map' f := Lp.norm_compMeasurePreserving f (measurePreserving_mul_left μ a⁻¹)

theorem translateLp_apply (a : G) (f : Lp ℂ p μ) :
    translateLp μ p a f =
      Lp.compMeasurePreserving (fun x ↦ a⁻¹ * x) (measurePreserving_mul_left μ a⁻¹) f :=
  rfl

theorem coeFn_translateLp (a : G) (f : Lp ℂ p μ) :
    ⇑(translateLp μ p a f) =ᵐ[μ] mtranslate a ⇑f :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_left μ a⁻¹)

@[simp]
theorem translateLp_one (f : Lp ℂ p μ) : translateLp μ p 1 f = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_translateLp μ p 1 f] with x hx
  simpa using hx

theorem translateLp_mul (a b : G) (f : Lp ℂ p μ) :
    translateLp μ p (a * b) f = translateLp μ p a (translateLp μ p b f) := by
  refine Lp.ext ?_
  have h3 : (⇑(translateLp μ p b f) ∘ fun x : G ↦ a⁻¹ * x)
      =ᵐ[μ] (mtranslate b ⇑f ∘ fun x : G ↦ a⁻¹ * x) :=
    (measurePreserving_mul_left μ a⁻¹).quasiMeasurePreserving.ae_eq_comp
      (coeFn_translateLp μ p b f)
  filter_upwards [coeFn_translateLp μ p (a * b) f,
    coeFn_translateLp μ p a (translateLp μ p b f), h3] with x hx1 hx2 hx3
  have hx3' : (translateLp μ p b f : G → ℂ) (a⁻¹ * x) = mtranslate b (⇑f) (a⁻¹ * x) := hx3
  rw [hx1, hx2]
  simp only [mtranslate_apply]
  rw [hx3']
  simp [mul_assoc]

@[simp]
theorem norm_translateLp (a : G) (f : Lp ℂ p μ) : ‖translateLp μ p a f‖ = ‖f‖ :=
  (translateLp μ p a).norm_map f

variable [LocallyCompactSpace G] [μ.Regular]

theorem continuous_translateLp (hp : p ≠ ∞) (f : Lp ℂ p μ) :
    Continuous fun a : G ↦ translateLp μ p a f := by
  have hgc : Continuous fun a : G ↦ (⟨fun x : G ↦ a⁻¹ * x, by fun_prop⟩ : C(G, G)) := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact continuous_fst.inv.mul continuous_snd
  simp only [translateLp_apply]
  exact Continuous.compMeasurePreservingLp (continuous_const : Continuous fun _ : G ↦ f) hgc
    (fun a ↦ measurePreserving_mul_left μ a⁻¹) hp

end TranslateLp

end MeasureTheory
