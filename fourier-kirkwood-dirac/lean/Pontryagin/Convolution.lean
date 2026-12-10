module
/- Copyright (c) 2026 The pontryagin contributors. Apache License 2.0.
Modified for Lean 4.36.0. See PONTRYAGIN-NOTICE.md and LICENSE-PONTRYAGIN.txt. -/

public import Pontryagin.Mathlib.CcFubini
public import Pontryagin.Translation
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.InnerProductSpace.Continuous

@[expose] public section

noncomputable section

open Function MeasureTheory Set Topology Filter
open scoped ENNReal Pointwise ComplexConjugate

namespace MeasureTheory

section MstarDef

variable {G : Type*} [CommGroup G]

def mstar (f : G → ℂ) : G → ℂ := fun x => conj (f x⁻¹)

@[simp]
theorem mstar_apply (f : G → ℂ) (x : G) : mstar f x = conj (f x⁻¹) := rfl

@[simp]
theorem mstar_mstar (f : G → ℂ) : mstar (mstar f) = f := by
  funext x
  simp

end MstarDef

section MstarTopology

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] {f : G → ℂ}

theorem _root_.Continuous.mstar (hf : Continuous f) : Continuous (mstar f) :=
  Complex.continuous_conj.comp (hf.comp continuous_inv)

theorem tsupport_mstar (f : G → ℂ) : tsupport (mstar f) = (tsupport f)⁻¹ := by
  have hsupp : support (mstar f) = (support f)⁻¹ := by
    ext x
    simp only [mem_support, mstar_apply, ne_eq, starRingEnd_apply, star_eq_zero, Set.mem_inv]
  unfold tsupport
  rw [hsupp, ← inv_closure]

theorem _root_.HasCompactSupport.mstar (hf : HasCompactSupport f) :
    HasCompactSupport (mstar f) := by
  have h := IsCompact.inv hf
  rwa [← tsupport_mstar] at h

end MstarTopology

section MconvDef

variable {G : Type*} [CommGroup G] [MeasurableSpace G]

def mconv (μ : Measure G) (f g : G → ℂ) : G → ℂ := fun x => ∫ y, f y * g (y⁻¹ * x) ∂μ

theorem mconv_apply (μ : Measure G) (f g : G → ℂ) (x : G) :
    mconv μ f g x = ∫ y, f y * g (y⁻¹ * x) ∂μ := rfl

end MconvDef

section Kernel

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {f g : G → ℂ}

theorem mconv_kernel_continuous (hf : Continuous f) (hg : Continuous g) :
    Continuous (uncurry fun x y : G => f y * g (y⁻¹ * x)) :=
  (hf.comp continuous_snd).mul (hg.comp (continuous_snd.inv.mul continuous_fst))

theorem mconv_kernel_support_subset :
    support (uncurry fun x y : G => f y * g (y⁻¹ * x)) ⊆
      (tsupport f * tsupport g) ×ˢ tsupport f := by
  rintro ⟨x, y⟩ hp
  have hp' : f y * g (y⁻¹ * x) ≠ 0 := hp
  have h1 : y ∈ tsupport f := subset_tsupport f (mem_support.mpr (left_ne_zero_of_mul hp'))
  have h2 : y⁻¹ * x ∈ tsupport g :=
    subset_tsupport g (mem_support.mpr (right_ne_zero_of_mul hp'))
  refine Set.mem_prod.mpr ⟨?_, h1⟩
  have h3 := Set.mul_mem_mul h1 h2
  rwa [mul_inv_cancel_left] at h3

private theorem mconv_kernel_hasCompactSupport (hf' : HasCompactSupport f)
    (hg' : HasCompactSupport g) :
    HasCompactSupport (uncurry fun x y : G => f y * g (y⁻¹ * x)) :=
  HasCompactSupport.of_support_subset_isCompact
    ((hf'.isCompact.mul hg'.isCompact).prod hf'.isCompact) mconv_kernel_support_subset

end Kernel

section Haar

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

theorem integral_mstar (f : G → ℂ) : ∫ x, mstar f x ∂μ = conj (∫ x, f x ∂μ) :=
  (integral_inv_eq_self (fun x => conj (f x)) μ).trans integral_conj

theorem measurePreserving_inv_mul (x : G) : MeasurePreserving (fun y => y⁻¹ * x) μ μ :=
  (measurePreserving_mul_right μ x).comp (Measure.measurePreserving_inv μ)

theorem eLpNorm_comp_inv {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} {f : G → E}
    (hf : AEStronglyMeasurable f μ) : eLpNorm (fun x => f x⁻¹) p μ = eLpNorm f p μ :=
  eLpNorm_comp_measurePreserving hf (Measure.measurePreserving_inv μ)

theorem MemLp.comp_inv {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} {f : G → E}
    (hf : MemLp f p μ) : MemLp (fun x => f x⁻¹) p μ :=
  hf.comp_measurePreserving (Measure.measurePreserving_inv μ)

theorem eLpNorm_mstar {p : ℝ≥0∞} {f : G → ℂ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (mstar f) p μ = eLpNorm f p μ :=
  (eLpNorm_congr_norm_ae (Complex.continuous_conj.comp_aestronglyMeasurable (hf.comp_quasiMeasurePreserving (Measure.measurePreserving_inv μ).quasiMeasurePreserving)) (hf.comp_quasiMeasurePreserving (Measure.measurePreserving_inv μ).quasiMeasurePreserving) (Eventually.of_forall fun x => by simp)).trans (eLpNorm_comp_inv μ hf)

theorem MemLp.mstar {p : ℝ≥0∞} {f : G → ℂ} (hf : MemLp f p μ) :
    MemLp (mstar f) p μ := by
  change eLpNorm _ _ _ < ∞
  rw [eLpNorm_mstar μ hf.aestronglyMeasurable]
  exact hf

theorem eLpNorm_shift {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} {g : G → E}
    (hg : AEStronglyMeasurable g μ) (x : G) :
    eLpNorm (fun y => g (y⁻¹ * x)) p μ = eLpNorm g p μ :=
  eLpNorm_comp_measurePreserving hg (measurePreserving_inv_mul μ x)

theorem MemLp.shift {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} {g : G → E}
    (hg : MemLp g p μ) (x : G) : MemLp (fun y => g (y⁻¹ * x)) p μ :=
  hg.comp_measurePreserving (measurePreserving_inv_mul μ x)

theorem memLp_two_shift {g : G → ℂ} (hg : MemLp g 2 μ) (x : G) :
    MemLp (fun y => g (y⁻¹ * x)) 2 μ :=
  hg.shift μ x

theorem eLpNorm_two_shift {g : G → ℂ} (hg : MemLp g 2 μ) (x : G) :
    eLpNorm (fun y => g (y⁻¹ * x)) 2 μ = eLpNorm g 2 μ :=
  eLpNorm_shift μ hg.aestronglyMeasurable x

theorem mconv_congr_ae {f f' g g' : G → ℂ} (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') :
    mconv μ f g = mconv μ f' g' := by
  funext x
  refine integral_congr_ae ?_
  have h : (fun y => g (y⁻¹ * x)) =ᵐ[μ] fun y => g' (y⁻¹ * x) :=
    (measurePreserving_inv_mul μ x).quasiMeasurePreserving.ae_eq_comp hg
  filter_upwards [hf, h] with y hy1 hy2
  exact congrArg₂ (· * ·) hy1 hy2

private theorem integral_integral_mconv_kernel {f g : G → ℂ}
    (hf : Continuous f) (hf' : HasCompactSupport f)
    (hg : Continuous g) (hg' : HasCompactSupport g) :
    ∫ x, ∫ y, f y * g (y⁻¹ * x) ∂μ ∂μ = (∫ x, f x ∂μ) * ∫ x, g x ∂μ := by
  refine (integral_integral_swap_of_hasCompactSupport
    (mconv_kernel_continuous hf hg) (mconv_kernel_hasCompactSupport hf' hg')).trans ?_
  calc ∫ y, ∫ x, f y * g (y⁻¹ * x) ∂μ ∂μ
      = ∫ y, f y * ∫ x, g x ∂μ ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        change ∫ x, f y * g (y⁻¹ * x) ∂μ = f y * ∫ x, g x ∂μ
        rw [integral_const_mul, integral_mul_left_eq_self g y⁻¹]
    _ = (∫ x, f x ∂μ) * ∫ x, g x ∂μ := integral_mul_const _ f

variable {f g h : G → ℂ}

theorem _root_.Continuous.mconv (hf : Continuous f) (hf' : HasCompactSupport f)
    (hg : Continuous g) (hg' : HasCompactSupport g) : Continuous (mconv μ f g) :=
  continuous_integral_right (mconv_kernel_continuous hf hg)
    (mconv_kernel_hasCompactSupport hf' hg')

theorem _root_.HasCompactSupport.mconv (hf' : HasCompactSupport f) (hg' : HasCompactSupport g) :
    HasCompactSupport (mconv μ f g) :=
  hasCompactSupport_integral_right (mconv_kernel_hasCompactSupport hf' hg')

theorem tsupport_mconv_subset (hf' : HasCompactSupport f) (hg' : HasCompactSupport g) :
    tsupport (mconv μ f g) ⊆ tsupport f * tsupport g := by
  refine closure_minimal (fun x hx => ?_) (hf'.isCompact.mul hg'.isCompact).isClosed
  by_contra hxmem
  have hzero : ∀ y, f y * g (y⁻¹ * x) = 0 := fun y => by
    by_contra hy
    refine hxmem ?_
    have h1 : y ∈ tsupport f := subset_tsupport f (mem_support.mpr (left_ne_zero_of_mul hy))
    have h2 : y⁻¹ * x ∈ tsupport g :=
      subset_tsupport g (mem_support.mpr (right_ne_zero_of_mul hy))
    have h3 := Set.mul_mem_mul h1 h2
    rwa [mul_inv_cancel_left] at h3
  exact hx (by simp [mconv_apply, hzero])

theorem integral_mconv_eq_mul (hf : Continuous f) (hf' : HasCompactSupport f)
    (hg : Continuous g) (hg' : HasCompactSupport g) :
    ∫ x, mconv μ f g x ∂μ = (∫ x, f x ∂μ) * ∫ x, g x ∂μ :=
  integral_integral_mconv_kernel μ hf hf' hg hg'

theorem integral_norm_mconv_le (hf : Continuous f) (hf' : HasCompactSupport f)
    (hg : Continuous g) (hg' : HasCompactSupport g) :
    ∫ x, ‖mconv μ f g x‖ ∂μ ≤ (∫ x, ‖f x‖ ∂μ) * ∫ x, ‖g x‖ ∂μ := by
  have hFc : Continuous (uncurry fun x y : G => ‖f y * g (y⁻¹ * x)‖) :=
    (mconv_kernel_continuous hf hg).norm
  have hFsupp : HasCompactSupport (uncurry fun x y : G => ‖f y * g (y⁻¹ * x)‖) :=
    (mconv_kernel_hasCompactSupport hf' hg').norm
  have h1 : Integrable (fun x => ‖mconv μ f g x‖) μ :=
    ((hf.mconv μ hf' hg hg').integrable_of_hasCompactSupport (hf'.mconv μ hg')).norm
  have h2 : Integrable (fun x => ∫ y, ‖f y * g (y⁻¹ * x)‖ ∂μ) μ :=
    integrable_integral_right hFc hFsupp
  have h3 : ∀ x, ‖mconv μ f g x‖ ≤ ∫ y, ‖f y * g (y⁻¹ * x)‖ ∂μ := fun x =>
    norm_integral_le_integral_norm _
  calc ∫ x, ‖mconv μ f g x‖ ∂μ
      ≤ ∫ x, ∫ y, ‖f y * g (y⁻¹ * x)‖ ∂μ ∂μ := integral_mono h1 h2 h3
    _ = ∫ y, ∫ x, ‖f y * g (y⁻¹ * x)‖ ∂μ ∂μ :=
        integral_integral_swap_of_hasCompactSupport hFc hFsupp
    _ = ∫ y, ‖f y‖ * ∫ x, ‖g x‖ ∂μ ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        change ∫ x, ‖f y * g (y⁻¹ * x)‖ ∂μ = ‖f y‖ * ∫ x, ‖g x‖ ∂μ
        calc ∫ x, ‖f y * g (y⁻¹ * x)‖ ∂μ
            = ∫ x, ‖f y‖ * ‖g (y⁻¹ * x)‖ ∂μ := by
              refine integral_congr_ae (Eventually.of_forall fun x => ?_)
              exact norm_mul _ _
          _ = ‖f y‖ * ∫ x, ‖g (y⁻¹ * x)‖ ∂μ := integral_const_mul _ _
          _ = ‖f y‖ * ∫ x, ‖g x‖ ∂μ := by
              rw [integral_mul_left_eq_self (fun x => ‖g x‖) y⁻¹]
    _ = (∫ x, ‖f x‖ ∂μ) * ∫ x, ‖g x‖ ∂μ := integral_mul_const _ _

theorem mconv_comm (f g : G → ℂ) : mconv μ f g = mconv μ g f := by
  funext x
  refine Eq.trans (integral_div_left_eq_self (fun y => f y * g (y⁻¹ * x)) μ x).symm ?_
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [div_eq_mul_inv, mul_comm]

theorem mconv_assoc (hf : Continuous f) (hf' : HasCompactSupport f)
    (hg : Continuous g) (hg' : HasCompactSupport g)
    (hh : Continuous h) (hh' : HasCompactSupport h) :
    mconv μ (mconv μ f g) h = mconv μ f (mconv μ g h) := by
  funext x
  have hKc : Continuous (uncurry fun z y : G => f y * g (y⁻¹ * z) * h (z⁻¹ * x)) :=
    ((hf.comp continuous_snd).mul (hg.comp (continuous_snd.inv.mul continuous_fst))).mul
      (hh.comp (continuous_fst.inv.mul continuous_const))
  have hKsupp : HasCompactSupport (uncurry fun z y : G => f y * g (y⁻¹ * z) * h (z⁻¹ * x)) := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((hf'.isCompact.mul hg'.isCompact).prod hf'.isCompact) fun p hp => ?_
    have hp' : f p.2 * g (p.2⁻¹ * p.1) ≠ 0 := left_ne_zero_of_mul hp
    exact mconv_kernel_support_subset hp'
  calc mconv μ (mconv μ f g) h x
      = ∫ z, (∫ y, f y * g (y⁻¹ * z) ∂μ) * h (z⁻¹ * x) ∂μ := rfl
    _ = ∫ z, ∫ y, f y * g (y⁻¹ * z) * h (z⁻¹ * x) ∂μ ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        exact (integral_mul_const _ _).symm
    _ = ∫ y, ∫ z, f y * g (y⁻¹ * z) * h (z⁻¹ * x) ∂μ ∂μ :=
        integral_integral_swap_of_hasCompactSupport hKc hKsupp
    _ = ∫ y, f y * ∫ z, g z * h (z⁻¹ * (y⁻¹ * x)) ∂μ ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        calc ∫ z, f y * g (y⁻¹ * z) * h (z⁻¹ * x) ∂μ
            = ∫ z, f y * (g (y⁻¹ * z) * h (z⁻¹ * x)) ∂μ := by simp_rw [mul_assoc]
          _ = f y * ∫ z, g (y⁻¹ * z) * h (z⁻¹ * x) ∂μ := integral_const_mul _ _
          _ = f y * ∫ z, g z * h (z⁻¹ * (y⁻¹ * x)) ∂μ := by
              refine congrArg (f y * ·) ?_
              refine Eq.trans
                (integral_mul_left_eq_self (fun z => g (y⁻¹ * z) * h (z⁻¹ * x)) y).symm ?_
              refine integral_congr_ae (Eventually.of_forall fun z => ?_)
              simp [mul_assoc]
    _ = mconv μ f (mconv μ g h) x := rfl

theorem mstar_mconv (f g : G → ℂ) : mstar (mconv μ f g) = mconv μ (mstar f) (mstar g) := by
  funext x
  calc mstar (mconv μ f g) x
      = conj (∫ y, f y * g (y⁻¹ * x⁻¹) ∂μ) := rfl
    _ = ∫ y, conj (f y * g (y⁻¹ * x⁻¹)) ∂μ := integral_conj.symm
    _ = ∫ y, conj (f y⁻¹ * g ((y⁻¹)⁻¹ * x⁻¹)) ∂μ :=
        (integral_inv_eq_self (fun y => conj (f y * g (y⁻¹ * x⁻¹))) μ).symm
    _ = ∫ y, mstar f y * mstar g (y⁻¹ * x) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp [mul_comm]

theorem mtranslate_mconv (a : G) (f g : G → ℂ) :
    mtranslate a (mconv μ f g) = mconv μ (mtranslate a f) g := by
  funext x
  calc mtranslate a (mconv μ f g) x
      = ∫ y, f y * g (y⁻¹ * (a⁻¹ * x)) ∂μ := rfl
    _ = ∫ y, f (a⁻¹ * (a * y)) * g ((a * y)⁻¹ * x) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp [mul_assoc]
    _ = ∫ y, f (a⁻¹ * y) * g (y⁻¹ * x) ∂μ :=
        integral_mul_left_eq_self (fun y => f (a⁻¹ * y) * g (y⁻¹ * x)) a
    _ = mconv μ (mtranslate a f) g x := rfl

theorem mconv_mtranslate (a : G) (f g : G → ℂ) :
    mtranslate a (mconv μ f g) = mconv μ f (mtranslate a g) := by
  funext x
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change f y * g (y⁻¹ * (a⁻¹ * x)) = f y * mtranslate a g (y⁻¹ * x)
  rw [mtranslate_apply, mul_left_comm y⁻¹ a⁻¹ x]

private theorem mconv_apply_eq_inner {f g : G → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (x : G) :
    mconv μ f g x = inner ℂ (MemLp.toLp (star f) hf.star)
      (translateLp μ 2 x (MemLp.toLp (fun y => g y⁻¹) (hg.comp_inv μ))) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  have hu := MemLp.coeFn_toLp hf.star
  have hv0 := MemLp.coeFn_toLp (hg.comp_inv μ)
  have hv1 := coeFn_translateLp μ 2 x (MemLp.toLp (fun y => g y⁻¹) (hg.comp_inv μ))
  have hv2 : mtranslate x ⇑(MemLp.toLp (fun y => g y⁻¹) (hg.comp_inv μ))
      =ᵐ[μ] mtranslate x fun y => g y⁻¹ :=
    (measurePreserving_mul_left μ x⁻¹).quasiMeasurePreserving.ae_eq_comp hv0
  filter_upwards [hu, hv1.trans hv2] with y hy1 hy2
  rw [RCLike.inner_apply, hy1, hy2]
  simp only [mtranslate_apply, Pi.star_apply, RCLike.star_def, RCLike.conj_conj,
    mul_inv_rev, inv_inv]
  exact mul_comm _ _

theorem norm_mconv_le_of_memLp_two {f g : G → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (x : G) :
    ‖mconv μ f g x‖ ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  rw [mconv_apply_eq_inner μ hf hg x]
  refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_
  rw [norm_translateLp, Lp.norm_toLp, Lp.norm_toLp, eLpNorm_star, eLpNorm_comp_inv μ hg.aestronglyMeasurable]

theorem continuous_mconv_of_memLp_two {f g : G → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Continuous (mconv μ f g) := by
  have key : mconv μ f g = fun x => inner ℂ (MemLp.toLp (star f) hf.star)
      (translateLp μ 2 x (MemLp.toLp (fun y => g y⁻¹) (hg.comp_inv μ))) :=
    funext fun x => mconv_apply_eq_inner μ hf hg x
  rw [key]
  exact continuous_const.inner
    (continuous_translateLp μ 2 ENNReal.ofNat_ne_top
      (MemLp.toLp (fun y => g y⁻¹) (hg.comp_inv μ)))

theorem mconv_mstar_self_one (f : G → ℂ) :
    mconv μ f (mstar f) 1 = ((∫ y, ‖f y‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  have hpt : ∀ y : G, f y * mstar f (y⁻¹ * 1) = ((‖f y‖ ^ 2 : ℝ) : ℂ) := fun y => by
    rw [mstar_apply, mul_one, inv_inv, RCLike.mul_conj]
    norm_cast
  calc mconv μ f (mstar f) 1
      = ∫ y, ((‖f y‖ ^ 2 : ℝ) : ℂ) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        exact hpt y
    _ = ((∫ y, ‖f y‖ ^ 2 ∂μ : ℝ) : ℂ) := integral_ofReal

end Haar

end MeasureTheory
