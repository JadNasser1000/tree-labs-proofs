import EdgeQuantiles
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog

namespace ModularTwelve
open Real MeasureTheory Set
open scoped Interval

private theorem cosine_log_mean {r : ℝ} (rp : 0<r) (ro : r<1) :
    (∫ t in 0..π,log (1+2*r*cos t+r^2))=0 := by
  let f := fun t : ℝ => log (1+2*r*cos t+r^2)
  have P (t : ℝ) : 0<1+2*r*cos t+r^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left (neg_one_le_cos t) rp.le,sq_pos_of_pos (sub_pos.mpr ro)]
  have C : Continuous f := by
    unfold f; exact Continuous.log (by fun_prop) (fun t => (P t).ne')
  have defn (t : ℝ) : f t=2*log ‖circleMap 0 1 t-(-(r:ℂ))‖ := by
    rw [←show ((2:ℕ):ℝ)=2 by norm_num,←log_pow,←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.neg_re,Complex.ofReal_re,Complex.sub_im,Complex.neg_im,
      Complex.ofReal_im,neg_zero,sub_zero,circleMap_zero_re,circleMap_zero_im,one_mul]
    dsimp only [f]; congr 1; nlinarith only [sin_sq_add_cos_sq t]
  have A := circleAverage_log_norm_sub_const₀ (a:=(-(r:ℂ))) (by simpa [abs_of_pos rp] using ro)
  unfold circleAverage at A
  rw [smul_eq_mul,mul_eq_zero] at A
  have Z := A.resolve_left (inv_ne_zero (mul_pos (by norm_num) pi_pos).ne')
  have full : (∫ t in 0..2*π,f t)=0 := by simp_rw [defn]; rw [intervalIntegral.integral_const_mul,Z,mul_zero]
  have sym (t : ℝ) : f (2*π-t)=f t := by simp [f,cos_sub]
  have mirror := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=π) f (2*π)
  simp only [sym,sub_zero,show 2*π-π=π by ring] at mirror
  have sum := intervalIntegral.integral_add_adjacent_intervals (C.intervalIntegrable (μ:=volume) 0 π)
    (C.intervalIntegrable (μ:=volume) π (2*π))
  change (∫ t in 0..π,f t)=0
  linarith only [full,mirror,sum]

/-- The final angular integral in the on-band Abel evaluation, with the exact
normalization of the original strip. -/
theorem band_angular_log_integral {x : ℝ} (xp : 0<x) :
    (∫ θ in 0..π/2, (1/2:ℝ)*log (cosh (π*x)^2-sin θ^2)-log (sin θ))=π^2*x/2 := by
  let q := π*x
  let r := exp (-(2*q))
  let Z := exp q
  let f := fun t : ℝ => log (1+2*r*cos t+r^2)
  have qp : 0<q := mul_pos pi_pos xp
  have rp : 0<r := exp_pos _
  have ro : r<1 := exp_lt_one_iff.mpr (by linarith only [qp])
  have zp : 0<Z := exp_pos _
  have P (t : ℝ) : 0<1+2*r*cos t+r^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left (neg_one_le_cos t) rp.le,sq_pos_of_pos (sub_pos.mpr ro)]
  have C : Continuous f := by
    unfold f; exact Continuous.log (by fun_prop) (fun t => (P t).ne')
  have val (θ : ℝ) :
      (1/2:ℝ)*log (cosh (π*x)^2-sin θ^2)=(q-log 2)+(1/2:ℝ)*f (2*θ) := by
    have rZ : r=(Z^2)⁻¹ := by dsimp only [r,Z]; rw [exp_neg,show 2*q=q+q by ring,exp_add,sq]
    have J : cosh q^2-sin θ^2=(Z/2)^2*(1+2*r*cos (2*θ)+r^2) := by
      rw [rZ,cosh_eq,exp_neg,cos_two_mul,←show Z=exp q from rfl,
        show cos θ^2=1-sin θ^2 by linarith only [sin_sq_add_cos_sq θ] ]
      field_simp; ring
    rw [show π*x=q from rfl,J,log_mul (sq_pos_of_pos (half_pos zp)).ne' (P _).ne',log_pow,
      log_div zp.ne' (by norm_num),show log Z=q from log_exp q]
    dsimp only [f]; push_cast; ring
  have z := cosine_log_mean rp ro
  have changeArg := intervalIntegral.integral_comp_mul_left (a:=(0:ℝ)) (b:=π/2) f
    (by norm_num : (2:ℝ)≠0)
  change (∫ t in 0..π, f t)=0 at z
  rw [mul_zero,show 2*(π/2)=π by ring,z,smul_zero] at changeArg
  have ci : Continuous (fun θ : ℝ => (q-log 2)+(1/2:ℝ)*f (2*θ)) :=
    continuous_const.add ((C.comp (continuous_const.mul continuous_id)).const_mul _)
  have si : IntervalIntegrable (fun θ : ℝ => log (sin θ)) volume 0 (π/2) := intervalIntegrable_log_sin
  have rr : IntervalIntegrable (fun θ : ℝ => (1/2:ℝ)*f (2*θ)) volume 0 (π/2) :=
    (((C.comp (continuous_const.mul continuous_id)).const_mul (1/2:ℝ)).intervalIntegrable _ _)
  simp_rw [val]
  rw [intervalIntegral.integral_sub (ci.intervalIntegrable _ _) si,
    intervalIntegral.integral_add (intervalIntegrable_const (c:=q-log 2)) rr,
    intervalIntegral.integral_const_mul,changeArg,intervalIntegral.integral_const,smul_eq_mul,
    integral_log_sin_zero_pi_div_two]
  dsimp only [q]; ring

end ModularTwelve
