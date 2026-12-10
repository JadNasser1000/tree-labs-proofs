import Tip

namespace ModularTwelve
open Real Set MeasureTheory

noncomputable def smoothPart (a q t : ℝ) := log (q+√(a^2+t))-log (q+a)
noncomputable def tangentSlope (a q : ℝ) := 1/(2*a*(q+a))

private theorem tangent {a q t : ℝ} (ha : 0<a) (hq : 0<q) (ht : 0≤a^2+t) :
    smoothPart a q t ≤ tangentSlope a q*t := by
  let r := √(a^2+t)
  have hr : 0≤r := Real.sqrt_nonneg _
  have hr2 : r^2=a^2+t := Real.sq_sqrt ht
  have hQa : 0<q+a := by positivity
  have hQr : 0<q+r := by linarith
  have hl := Real.log_le_sub_one_of_pos (div_pos hQr hQa)
  rw [Real.log_div hQr.ne' hQa.ne'] at hl
  apply le_trans hl
  change (q+r)/(q+a)-1 ≤ 1/(2*a*(q+a))*t
  field_simp
  nlinarith [sq_nonneg (r-a)]

private theorem smooth_nonneg {a q : ℝ} (ha : 0<a) (hq : 0<q) (y : ℝ) :
    0 ≤ smoothPart a q (y^2) := by
  have h := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg y) : a^2≤a^2+y^2)
  rw [Real.sqrt_sq ha.le] at h
  exact sub_nonneg.mpr (Real.log_le_log (by positivity) (by linarith))

theorem smooth_tip_int {a q : ℝ} (ha : 0<a) (hq : 0<q) :
    IntervalIntegrable (fun y => smoothPart a q (y^2)/y^2) volume 0 1 := by
  apply (intervalIntegrable_const (c:=tangentSlope a q)).mono_fun'
    (by apply Measurable.aestronglyMeasurable; unfold smoothPart; fun_prop)
  apply ae_restrict_of_forall_mem measurableSet_uIoc
  intro y hy
  have hy0 : 0<y := by simpa using hy.1
  change ‖smoothPart a q (y^2)/y^2‖ ≤ tangentSlope a q
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (smooth_nonneg ha hq y) (sq_nonneg _))]
  exact (div_le_iff₀ (by positivity)).2 (tangent ha hq (by positivity))

theorem cauchy_weight_mass {b : ℝ} (hb : 0<b) :
    (∫ y in (0:ℝ)..1, 1/(b^2+y^2)) = arctan (1/b)/b := by
  have der (y : ℝ) : HasDerivAt (fun u : ℝ => arctan (u/b)/b) (1/(b^2+y^2)) y := by
    apply (((hasDerivAt_arctan (y/b)).comp y ((hasDerivAt_id y).div_const b)).div_const b).congr_deriv
    have h1 : 0<1+(y/b)^2 := by positivity
    field_simp
  have hi : Continuous (fun y : ℝ => 1/(b^2+y^2)) := by
    fun_prop (disch := first | positivity | intro y; positivity)
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => der y) (hi.intervalIntegrable 0 1)

theorem smooth_weight_int {a q b : ℝ} (hq : 0<q) (hb : 0<b) :
    IntervalIntegrable (fun y => smoothPart a q (y^2)/(b^2+y^2)) volume 0 1 := by
  apply Continuous.intervalIntegrable
  unfold smoothPart
  fun_prop (disch := first | positivity | intro y; positivity)

theorem smooth_comparison {a q b : ℝ} (ha : 0<a) (hq : 0<q) (hb : 0<b) (hba : b≤a) :
    π/(2*b)*smoothPart a q (-(b^2)) + (∫ y in (0:ℝ)..1, smoothPart a q (y^2)/y^2) -
      (∫ y in (0:ℝ)..1,smoothPart a q (y^2)/(b^2+y^2)) ≤ 0 := by
  let d := tangentSlope a q
  have hd : 0<d := by dsimp [d,tangentSlope]; positivity
  have neg := tangent (t := -(b^2)) ha hq (by nlinarith [mul_nonneg (sub_nonneg.mpr hba) (show 0≤a+b by linarith)])
  have hi : Continuous (fun y : ℝ => d*b^2*(1/(b^2+y^2))) := by
    fun_prop (disch := first | positivity | intro y; positivity)
  have comp : (∫ y in (0:ℝ)..1,smoothPart a q (y^2)/y^2 - smoothPart a q (y^2)/(b^2+y^2))
      ≤ ∫ y in (0:ℝ)..1, d*b^2*(1/(b^2+y^2)) := by
    apply intervalIntegral.integral_mono_on zero_le_one ((smooth_tip_int ha hq).sub (smooth_weight_int hq hb))
      (hi.intervalIntegrable 0 1)
    intro y _
    by_cases hy : y=0
    · subst y
      simp [smoothPart,Real.sqrt_sq ha.le]
      positivity
    have hy2 := sq_pos_of_ne_zero hy
    have hden : 0<b^2+y^2 := by positivity
    have hf : smoothPart a q (y^2) ≤ d*y^2 := tangent ha hq (by positivity)
    have alg : smoothPart a q (y^2)/y^2 - smoothPart a q (y^2)/(b^2+y^2) =
        smoothPart a q (y^2)/y^2 * (b^2/(b^2+y^2)) := by field_simp; ring
    rw [alg,show d*b^2*(1/(b^2+y^2)) = d*(b^2/(b^2+y^2)) by ring]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hy2).2 hf) (by positivity)
  rw [intervalIntegral.integral_sub (smooth_tip_int ha hq) (smooth_weight_int hq hb),
    intervalIntegral.integral_const_mul,cauchy_weight_mass hb] at comp
  have hn : π/(2*b)*smoothPart a q (-(b^2)) ≤ π/(2*b)*(d*(-(b^2))) :=
    mul_le_mul_of_nonneg_left neg (by positivity)
  have he : π/(2*b)*(d*(-(b^2))) + d*b^2*(arctan (1/b)/b) =
      (d*b)*(arctan (1/b)-π/2) := by field_simp; ring
  rw [add_sub_assoc]
  exact (add_le_add hn comp).trans (he.trans_le (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hd.le hb.le)
    (sub_nonpos.mpr (Real.arctan_lt_pi_div_two _).le)))

end ModularTwelve
