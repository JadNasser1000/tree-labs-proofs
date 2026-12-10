import WeightedStrip

namespace ModularTwelve
open Real Set MeasureTheory
open scoped Interval

noncomputable def pairWeight (b t : ℝ) := √t/(2*(1+b^2*t))
noncomputable def pairValue (b t : ℝ) := pairWeight b t*(Real.log (1-t)-Real.log t)

private theorem weight_order {b u v : ℝ} (hb : 0≤b) (hb1 : b≤1)
    (hu : 0≤u) (huv : u≤v) (hv1 : v≤1) : pairWeight b u ≤ pairWeight b v := by
  have hv := hu.trans huv
  have hU := Real.sqrt_nonneg u
  have hV := Real.sqrt_nonneg v
  have hs := Real.sqrt_le_sqrt huv
  have hv' : √v ≤ 1 := (Real.sqrt_le_one.mpr hv1)
  have hp : b^2*(√u*√v) ≤ 1 := by
    have hb' : b^2 ≤ 1 := pow_le_one₀ hb hb1
    have hh := mul_le_mul (hs.trans hv') hv' hV zero_le_one
    nlinarith [mul_le_mul_of_nonneg_right hb' (mul_nonneg hU hV)]
  unfold pairWeight
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hp)
  nlinarith only [h, show √u*(√v)^2=√u*v by rw [Real.sq_sqrt hv],
    show (√u)^2*√v=u*√v by rw [Real.sq_sqrt hu] ]

private theorem reflected_sign {b t : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (ht : t ∈ Icc (0:ℝ) 1) :
    pairValue b t+pairValue b (1-t) ≤ 0 := by
  have h0 := ht.1
  have h1 := ht.2
  by_cases e : t=0 ∨ t=1
  · rcases e with rfl|rfl <;> simp [pairValue,pairWeight]
  push Not at e
  have ht0 : 0<t := lt_of_le_of_ne h0 e.1.symm
  have ht1 : t<1 := lt_of_le_of_ne h1 e.2
  have dpos : 0<1-t := sub_pos.mpr ht1
  have key : pairValue b t+pairValue b (1-t) =
      (pairWeight b t-pairWeight b (1-t))*(Real.log (1-t)-Real.log t) := by
    simp only [pairValue,sub_sub_cancel]
    ring
  rw [key]
  rcases le_total t (1-t) with le | le
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (weight_order hb hb1 h0 le (by linarith)))
      (sub_nonneg.mpr (Real.log_le_log ht0 le))
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (weight_order hb hb1 dpos.le le h1))
      (sub_nonpos.mpr (Real.log_le_log dpos le))

/-- The signed tail correction in the real-integral proof of the sharp physical slit bound.
Substitution t=u² and reflection t↦1-t account for the endpoint logarithms. -/
theorem potential_tail_nonpos {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    (∫ u in (0:ℝ)..1, u^2/(1+b^2*u^2)*(Real.log (1-u^2)-Real.log (u^2))) ≤ 0 := by
  let P := pairValue b
  have trans := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a:=0) (b:=1) (f:=fun u : ℝ => u^2) (f':=fun u => 2*u) (g:=P) (by fun_prop)
    (fun u _ => by simpa using hasDerivAt_pow 2 u)
    (fun u hu => by have hu' : 0 < u := by simpa using hu.1
                    positivity)
  have eq : (∫ u in (0:ℝ)..1, u^2/(1+b^2*u^2)*(Real.log (1-u^2)-Real.log (u^2))) =
      ∫ t in (0:ℝ)..1, P t := by
    have ht : (∫ u in (0:ℝ)..1, P (u^2)*(2*u)) = ∫ t in (0:ℝ)..1, P t := by simpa using trans
    refine Eq.trans ?_ ht
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro u hu
    simp only [P,pairValue,pairWeight,Real.sqrt_sq hu.1.le, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [eq]
  have logI : IntervalIntegrable (fun t : ℝ => Real.log (1-t)-Real.log t) volume 0 1 :=
    ((analyticOnNhd_const.sub analyticOnNhd_id).meromorphicOn.intervalIntegrable_log).sub
      analyticOnNhd_id.meromorphicOn.intervalIntegrable_log
  have wc : ContinuousOn (pairWeight b) (uIcc (0:ℝ) 1) := by
    intro t ht
    have ht0 : 0 ≤ t := by simpa using ht.1
    unfold pairWeight
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have pint : IntervalIntegrable P volume 0 1 := logI.continuousOn_mul wc
  have rev : (∫ t in (0:ℝ)..1, P (1-t)) = ∫ t in (0:ℝ)..1,P t := by
    rw [intervalIntegral.integral_comp_sub_left]
    simp
  have pri : IntervalIntegrable (fun t => P (1-t)) volume 0 1 := by
    simpa using (pint.comp_sub_left 1).symm
  have hh : (∫ t in (0:ℝ)..1, P t+P (1-t)) ≤ 0 := by
    simpa using intervalIntegral.integral_mono_on (μ:=volume) zero_le_one (pint.add pri) (intervalIntegrable_const (c:=(0:ℝ))) (fun t ht => reflected_sign hb hb1 ht)
  rw [intervalIntegral.integral_add pint pri, rev] at hh
  linarith

end ModularTwelve
