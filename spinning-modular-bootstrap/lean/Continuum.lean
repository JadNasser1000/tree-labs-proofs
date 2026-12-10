import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ModularTwelve
open MeasureTheory Set Filter
open scoped ENNReal

/-- The continuum selection on a normalized slice-parameter space. -/
theorem good_slice {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (P : X → Prop) (hP : ∀ᵐ x ∂μ, P x)
    (I E : X → ℝ) (hi : Integrable I μ) (he : Integrable E μ)
    (he0 : ∀ x, 0 ≤ E x) (j : ℝ)
    (hI : j/12 < ∫ x, I x ∂μ) (hE : (∫ x, E x ∂μ) ≤ 4*j) :
    ∃ x, P x ∧ j/24 < I x ∧ E x ≤ 96*I x := by
  by_contra! hn
  have hj : 0 ≤ j := by linarith [integral_nonneg (μ := μ) he0]
  have hpoint : ∀ᵐ x ∂μ, I x ≤ j/24 + E x/96 := by
    filter_upwards [hP] with x hxP
    by_cases hx : j/24 < I x
    · have := hn x hxP hx
      linarith
    · have := he0 x
      linarith
  have h := integral_mono_ae hi ((integrable_const (j/24)).add (he.div_const 96)) hpoint
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_const _) (he.div_const _), integral_const,
    integral_div] at h
  simp at h
  linarith

/-- Actual product-measure version. The selected objects are one-dimensional integrals. -/
theorem fubini_good_slice {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [SFinite ν]
    (inside outside : X × Y → ℝ) (hi : Integrable inside (μ.prod ν))
    (he : Integrable outside (μ.prod ν)) (he0 : ∀ p, 0 ≤ outside p)
    (j : ℝ) (hI : j/12 < ∫ p, inside p ∂μ.prod ν)
    (hE : (∫ p, outside p ∂μ.prod ν) ≤ 4*j) :
    ∃ x, (Integrable (fun y => inside (x,y)) ν ∧ Integrable (fun y => outside (x,y)) ν) ∧
      j/24 < ∫ y, inside (x,y) ∂ν ∧
      (∫ y, outside (x,y) ∂ν) ≤ 96*(∫ y, inside (x,y) ∂ν) := by
  rw [integral_prod _ hi] at hI
  rw [integral_prod _ he] at hE
  exact good_slice μ _ (hi.prod_right_ae.and he.prod_right_ae) _ _ hi.integral_prod_left he.integral_prod_left
    (fun x => integral_nonneg (fun y => he0 (x,y))) j hI hE

/-- Jensen for a regularized logarithm on a subprobability space, via its tangent line.
Use U = 1 + the weighted boundary modulus. -/
theorem log_subprob {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (U : X → ℝ) (hp : ∀ x, 1 ≤ U x) (hi : Integrable U μ)
    (hlog : Integrable (fun x => Real.log (U x)) μ)
    (hm : μ.real univ ≤ 1) :
    (∫ x, Real.log (U x) ∂μ) ≤ Real.log (1 + ∫ x, U x ∂μ) := by
  let a := 1 + ∫ x, U x ∂μ
  have hn : 0 ≤ ∫ x, U x ∂μ := integral_nonneg (fun x => le_trans zero_le_one (hp x))
  have ha : 1 ≤ a := by dsimp [a]; linarith
  have hap : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have point (x : X) : Real.log (U x) ≤ Real.log a + U x/a - 1 := by
    have ux := lt_of_lt_of_le zero_lt_one (hp x)
    have h := Real.log_le_sub_one_of_pos (div_pos ux hap)
    rw [Real.log_div ux.ne' hap.ne'] at h
    linarith
  have hb := integral_mono hlog (((integrable_const (Real.log a)).add (hi.div_const a)).sub
    (integrable_const 1)) point
  simp only [Pi.sub_apply, Pi.add_apply] at hb
  have hadd : Integrable (fun x => Real.log a + U x/a) μ :=
    (integrable_const _).add (hi.div_const _)
  rw [integral_sub hadd (integrable_const _),
    integral_add (integrable_const _) (hi.div_const _), integral_div, integral_const,
    integral_const] at hb
  simp only [smul_eq_mul, mul_one] at hb
  -- A tangent bound on the missing mass at value 1.
  have ht := Real.log_le_sub_one_of_pos (inv_pos.mpr hap)
  rw [Real.log_inv] at ht
  have hpad := mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ Real.log a + a⁻¹ - 1 by linarith)
  have heq : (∫ x, U x ∂μ)/a = 1 - a⁻¹ := by
    apply (div_eq_iff hap.ne').2
    rw [sub_mul, one_mul, inv_mul_cancel₀ hap.ne']
    dsimp [a]; ring
  rw [heq] at hb
  have hmass : 0 ≤ μ.real univ := measureReal_nonneg
  have hextra := mul_nonneg hmass (inv_nonneg.mpr hap.le)
  change _ ≤ Real.log a
  nlinarith

/-- Tonelli for the nonnegative boundary modulus and moving slit parameter. -/
theorem averaged_boundary_mass {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [SFinite ν]
    (K : X → Y → ℝ≥0∞) (U : Y → ℝ≥0∞) (B : ℝ≥0∞)
    (hk : Measurable (Function.uncurry K)) (hu : Measurable U)
    (hB : ∀ y, (∫⁻ x, K x y ∂μ) ≤ B) :
    (∫⁻ x, ∫⁻ y, U y * K x y ∂ν ∂μ) ≤ B * ∫⁻ y, U y ∂ν := by
  rw [lintegral_lintegral_swap (f := fun x y => U y * K x y)
    ((hu.comp measurable_snd).mul hk).aemeasurable]
  rw [← lintegral_const_mul _ hu]
  apply lintegral_mono
  intro y
  have hy : Measurable (fun x => K x y) := hk.comp (measurable_id.prodMk measurable_const)
  change (∫⁻ x, U y * K x y ∂μ) ≤ B * U y
  rw [lintegral_const_mul _ hy]
  simpa [mul_comm] using mul_le_mul_right (hB y) (U y)

end ModularTwelve
