import Tip
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

namespace ModularTwelve
open Real MeasureTheory Set

private noncomputable def LC (t : ℝ) := log (cos t)
noncomputable def cosineSum (b t : ℝ) :=
  log (1+b^2) + LC (t+arctan b) + LC (t-arctan b)-2*LC t

private theorem lc_int (u v : ℝ) : IntervalIntegrable LC volume u v := intervalIntegrable_log_cos

private theorem lc_add (a u v : ℝ) : IntervalIntegrable (fun t => LC (t+a)) volume u v :=
  by simpa using (lc_int (u+a) (v+a)).comp_add_right a

private theorem lc_sub (a u v : ℝ) : IntervalIntegrable (fun t => LC (t-a)) volume u v :=
  by simpa [sub_eq_add_neg] using lc_add (-a) u v

private theorem sum_int (b u v : ℝ) : IntervalIntegrable (cosineSum b) volume u v :=
  ((intervalIntegrable_const.add (lc_add _ _ _)).add (lc_sub _ _ _)).sub ((lc_int _ _).const_mul 2)

/-- Exact cancellation of the three logarithmic cosine integrals after translating by arctan b. -/
theorem cosine_shift_integral (b : ℝ) :
    (∫ t in (0:ℝ)..π/2, cosineSum b t) = (π/2)*log (1+b^2) := by
  let h := π/2
  let a := arctan b
  have period : Function.Periodic LC π := by intro x; simp [LC,Real.cos_add_pi]
  have ev (x : ℝ) : LC (-x) = LC x := by simp [LC]
  have shift (a : ℝ) :
      (∫ t in (0:ℝ)..h, LC (t+a)) + (∫ t in (0:ℝ)..h, LC (t-a)) =
      ∫ t in -h..h, LC (t+a) := by
    have sec : (∫ t in (0:ℝ)..h, LC (t-a)) = ∫ t in -h..0,LC (t+a) := by
      have hi := intervalIntegral.integral_comp_neg (a:=(0:ℝ)) (b:=h) (fun t => LC (t+a))
      have he (t : ℝ) : LC (-t+a) = LC (t-a) := by rw [show -t+a= -(t-a) by ring,ev]
      simpa [he] using hi
    rw [sec,add_comm, intervalIntegral.integral_add_adjacent_intervals (lc_add ..) (lc_add ..)]
  have base := shift 0
  simp only [add_zero,sub_zero] at base
  have same : (∫ t in -h..h, LC (t+a)) = ∫ t in -h..h, LC t := by
    rw [intervalIntegral.integral_comp_add_right]
    have hs := period.intervalIntegral_add_eq (-h+a) (-h)
    simpa [h, show -(π/2)+a+π=π/2+a by ring, show -(π/2)+π=π/2 by ring] using hs
  change (∫ t in (0:ℝ)..h, (log (1+b^2)+LC (t+a)+LC (t-a))-2*LC t) = h*log (1+b^2)
  rw [intervalIntegral.integral_sub ((intervalIntegrable_const.add (lc_add ..)).add (lc_sub ..)) ((lc_int ..).const_mul 2),
    intervalIntegral.integral_add (intervalIntegrable_const.add (lc_add ..)) (lc_sub ..),
    intervalIntegral.integral_add intervalIntegrable_const (lc_add ..),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const]
  simp only [sub_zero,smul_eq_mul]
  linarith [shift a]

private theorem sum_value (b t : ℝ) (ht : cos t≠0) (hy : 1-b^2*(tan t)^2≠0) :
    cosineSum b t=log (1-b^2*(tan t)^2) := by
  let d := √(1+b^2)
  have hd : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have hs : d^2=1+b^2 := Real.sq_sqrt (by positivity)
  have prod : (1+b^2)*cos (t+arctan b)*cos (t-arctan b)/(cos t)^2 = 1-b^2*(tan t)^2 := by
    rw [cos_add,cos_sub,cos_arctan,sin_arctan,tan_eq_sin_div_cos,← hs]
    field_simp
    rw [Real.sqrt_sq hd.le]
    ring
  have hp : cos (t+arctan b)≠0 := by intro h; simp [h] at prod; exact hy prod.symm
  have hm : cos (t-arctan b)≠0 := by intro h; simp [h] at prod; exact hy prod.symm
  rw [← prod,Real.log_div (mul_ne_zero (mul_ne_zero (by positivity) hp) hm) (pow_ne_zero _ ht),
    Real.log_mul (mul_ne_zero (by positivity) hp) hm,Real.log_mul (by positivity) hp,Real.log_pow]
  simp [cosineSum,LC]

/-- Compact-interval form of the full Cauchy integral of log|1-y²|.
Inverting the original variable on its tail puts both integrals on (0,1). -/
theorem cauchy_log_quadratic {b : ℝ} (hb : 0 < b) :
    (∫ y in (0:ℝ)..1, log (1-y^2)*(b/(b^2+y^2))) +
    (∫ u in (0:ℝ)..1, (log (1-u^2)-2*log u)*(b/(1+b^2*u^2))) =
      (π/2)*log (1+b^2) := by
  let t0 := arctan (1/b)
  have split : (∫ t in (0:ℝ)..t0,cosineSum b t) + (∫ t in t0..π/2,cosineSum b t) =
      (π/2)*log (1+b^2) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (sum_int ..) (sum_int ..),cosine_shift_integral]
  have first : (∫ y in (0:ℝ)..1, log (1-y^2)*(b/(b^2+y^2))) = ∫ t in (0:ℝ)..t0,cosineSum b t := by
    have hd (y : ℝ) : HasDerivAt (fun u : ℝ => arctan (u/b)) (b/(b^2+y^2)) y := by
      apply ((hasDerivAt_arctan (y/b)).comp y ((hasDerivAt_id y).div_const b)).congr_deriv
      have h1 : 0 < 1+(y/b)^2 := by positivity
      field_simp
    have J := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a:=(0:ℝ)) (b:=1) (g:=cosineSum b)
      (continuous_iff_continuousAt.mpr (fun y => (hd y).continuousAt)).continuousOn
      (fun y _ => hd y) (fun y _ => by positivity)
    simp only [zero_div,arctan_zero] at J
    refine Eq.trans ?_ J
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro y hy
    have e : 1-b^2*tan (arctan (y/b))^2=1-y^2 := by rw [tan_arctan]; field_simp
    have hn : 0<1-y^2 := by nlinarith [mul_pos (sub_pos.mpr hy.2) (by linarith [hy.1] : 0<1+y)]
    change _ = cosineSum b (arctan (y/b))*(b/(b^2+y^2))
    rw [sum_value b _ (cos_arctan_pos _).ne' (e ▸ hn.ne'), e]
  have second : (∫ u in (0:ℝ)..1, (log (1-u^2)-2*log u)*(b/(1+b^2*u^2))) = ∫ t in t0..π/2,cosineSum b t := by
    let f := fun u : ℝ => arctan (b*u)
    let F := fun t : ℝ => cosineSum b (π/2-t)
    have hd (y : ℝ) : HasDerivAt f (b/(1+b^2*y^2)) y := by
      apply ((hasDerivAt_arctan (b*y)).comp y ((hasDerivAt_id y).const_mul b)).congr_deriv
      simp [mul_pow,div_eq_mul_inv,mul_comm]
    have J := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a:=(0:ℝ)) (b:=1) (g:=F)
      (continuous_iff_continuousAt.mpr (fun y => (hd y).continuousAt)).continuousOn
      (fun y _ => hd y) (fun y _ => by positivity)
    have cut : t0=π/2-arctan b := by simpa [t0,one_div] using arctan_inv_of_pos hb
    have shift : (∫ t in f 0..f 1, F t) = ∫ t in t0..π/2,cosineSum b t := by
      simp [f,F,intervalIntegral.integral_comp_sub_left,cut]
    refine Eq.trans ?_ (J.trans shift)
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro y hy
    have hp := hy.1
    have hn : 0<1-y^2 := by nlinarith [mul_pos (sub_pos.mpr hy.2) (by linarith : 0<1+y)]
    have ct : cos (π/2-f y) ≠ 0 := by dsimp only [f]; rw [cos_pi_div_two_sub,sin_arctan]; positivity
    have et : 1-b^2*tan (π/2-f y)^2 = -(1-y^2)/y^2 := by
      dsimp only [f]; rw [tan_pi_div_two_sub,tan_arctan]; field_simp; ring
    have heq := sum_value b (π/2-f y) ct (et ▸ div_ne_zero (neg_ne_zero.mpr hn.ne') (pow_ne_zero _ hp.ne'))
    rw [et,Real.log_div (neg_ne_zero.mpr hn.ne') (pow_ne_zero _ hp.ne'), Real.log_pow,Real.log_neg_eq_log] at heq
    change _ = cosineSum b (π/2-f y)*(b/(1+b^2*y^2))
    rw [heq]
    norm_num
  rw [first,second]
  exact split

end ModularTwelve
