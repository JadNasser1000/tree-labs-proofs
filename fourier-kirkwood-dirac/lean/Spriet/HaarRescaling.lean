module
public import Spriet.Kernels
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal ComplexConjugate
namespace Spriet
variable {X : Type*} [MeasurableSpace X] (m : Measure X) (c : ℝ≥0∞) (hc : c ≠ 0) (hf : c ≠ ∞)

/-- Change the measure representative and keep the same function. -/
def reweightL2 : Lp ℂ 2 m ≃ₗ[ℂ] Lp ℂ 2 (c • m) := by
  let T (f : Lp ℂ 2 m) := ((Lp.memLp f).smul_measure (c := c) hf).toLp _
  have hT (f : Lp ℂ 2 m) : T f =ᵐ[m] f := Measure.ae_ennreal_smul_measure_iff hc |>.mp
    (((Lp.memLp f).smul_measure (c := c) hf).coeFn_toLp)
  let L : Lp ℂ 2 m →ₗ[ℂ] Lp ℂ 2 (c • m) :=
    { toFun := T
      map_add' f g := by
        apply Lp.ext
        apply (Measure.ae_ennreal_smul_measure_iff hc).mpr
        have hadd := (Measure.ae_ennreal_smul_measure_iff hc).mp (Lp.coeFn_add (T f) (T g))
        filter_upwards [hT (f+g), hT f, hT g, hadd, Lp.coeFn_add f g] with x hv h₁ h₂ h₃ h₄
        simpa only [Pi.add_apply] using hv.trans (h₄.trans ((congrArg₂ (·+·) h₁.symm h₂.symm).trans h₃.symm))
      map_smul' s f := by
        apply Lp.ext
        apply (Measure.ae_ennreal_smul_measure_iff hc).mpr
        have hsm := (Measure.ae_ennreal_smul_measure_iff hc).mp (Lp.coeFn_smul s (T f))
        filter_upwards [hT (s • f), hT f, hsm, Lp.coeFn_smul s f] with x hv h₁ h₂ h₃
        simpa only [Pi.smul_apply, RingHom.id_apply] using hv.trans (h₃.trans ((congrArg (s • ·) h₁.symm).trans h₂.symm)) }
  apply LinearEquiv.ofBijective L
  constructor
  · intro f g he
    apply Lp.ext
    exact (hT f).symm.trans ((show T f = T g from he) ▸ hT g)
  · intro g
    have hm : MemLp (fun x => g x) 2 m :=
      (Lp.memLp g).of_measure_le_smul (c := c⁻¹) (ENNReal.inv_ne_top.mpr hc)
        (by rw [smul_smul, ENNReal.inv_mul_cancel hc hf, one_smul])
    refine ⟨hm.toLp _, Lp.ext ((Measure.ae_ennreal_smul_measure_iff hc).mpr ?_)⟩
    exact (hT _).trans hm.coeFn_toLp

theorem reweightL2_ae (f : Lp ℂ 2 m) : reweightL2 m c hc hf f =ᵐ[m] f :=
  (Measure.ae_ennreal_smul_measure_iff hc).mp (((Lp.memLp f).smul_measure (c := c) hf).coeFn_toLp)

theorem reweightL2_norm_sq (f : Lp ℂ 2 m) :
    ‖reweightL2 m c hc hf f‖ ^ 2 = c.toReal * ‖f‖ ^ 2 := by
  rw [l2_norm_sq_integral, integral_smul_measure, l2_norm_sq_integral]
  exact congrArg (c.toReal * ·) (integral_congr_ae ((reweightL2_ae m c hc hf f).mono
    fun _ hx => congrArg (fun z : ℂ => ‖z‖ ^ 2) hx))

/-- Transfer an isometry from L²(c m) → L²(n) to L²(m) → L²(c n).
The factor c⁻¹ in its values compensates for both norm changes. -/
def moveFourierWeight {Y : Type*} [MeasurableSpace Y] (n : Measure Y)
    (F : Lp ℂ 2 (c • m) ≃ₗᵢ[ℂ] Lp ℂ 2 n) : Lp ℂ 2 m ≃ₗᵢ[ℂ] Lp ℂ 2 (c • n) := by
  let E := ((reweightL2 m c hc hf).trans F.toLinearEquiv).trans (reweightL2 n c hc hf)
  let W : Lp ℂ 2 m →ₗ[ℂ] Lp ℂ 2 (c • n) := ((c.toReal⁻¹ : ℝ) : ℂ) • E.toLinearMap
  have hp : 0 < c.toReal := ENNReal.toReal_pos hc hf
  let L : Lp ℂ 2 m →ₗᵢ[ℂ] Lp ℂ 2 (c • n) :=
    { toLinearMap := W
      norm_map' f := by
        change ‖((c.toReal⁻¹ : ℝ) : ℂ) • E f‖ = ‖f‖
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [norm_smul, mul_pow]
        change ‖((c.toReal⁻¹ : ℝ) : ℂ)‖ ^ 2 * ‖reweightL2 n c hc hf (F (reweightL2 m c hc hf f))‖ ^ 2 = _
        rw [reweightL2_norm_sq, F.norm_map, reweightL2_norm_sq]
        simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
        field_simp }
  apply LinearIsometryEquiv.ofSurjective L
  intro g
  use E.symm ((c.toReal : ℂ) • g)
  change ((c.toReal⁻¹ : ℝ) : ℂ) • E (E.symm _) = g
  rw [E.apply_symm_apply, smul_smul]
  have hn : (c.toReal : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  simp [hn]

theorem moveFourierWeight_ae {Y : Type*} [MeasurableSpace Y] (n : Measure Y)
    (F : Lp ℂ 2 (c • m) ≃ₗᵢ[ℂ] Lp ℂ 2 n) (f : Lp ℂ 2 m) :
    moveFourierWeight m c hc hf n F f =ᵐ[n] fun y =>
      ((c.toReal⁻¹ : ℝ) : ℂ) * F (reweightL2 m c hc hf f) y := by
  let g := F (reweightL2 m c hc hf f)
  have h := (Measure.ae_ennreal_smul_measure_iff hc).mp
    (Lp.coeFn_smul ((c.toReal⁻¹ : ℝ) : ℂ) (reweightL2 n c hc hf g))
  change (((c.toReal⁻¹ : ℝ) : ℂ) • reweightL2 n c hc hf g : Lp ℂ 2 (c • n)) =ᵐ[n] _
  filter_upwards [h, reweightL2_ae n c hc hf g] with y hy he
  exact hy.trans (congrArg (((c.toReal⁻¹ : ℝ) : ℂ) * ·) he)
end Spriet
