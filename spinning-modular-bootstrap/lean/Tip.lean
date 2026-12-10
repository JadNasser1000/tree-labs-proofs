import Potential
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

namespace ModularTwelve
open Real Filter Set MeasureTheory
open scoped Topology

noncomputable def Utip (a q y : ℝ) := log (q+√(a^2+y^2))-log (1-y^2)/2
noncomputable def Ttip (a q y : ℝ) := log (√(a^2+y^2)+q*y)-log a-log (1-y^2)/2
noncomputable def tipPrimitive (a q y : ℝ) := Ttip a q y-(Utip a q y-log (q+a))/y

private theorem tip_der {a q y : ℝ} (ha : 0<a) (hq : 0<q) (hsq : q^2=1+a^2)
    (hy : 0<y) (hy1 : y<1) : HasDerivAt (tipPrimitive a q)
    ((Utip a q y-log (q+a))/y^2) y := by
  let d := √(a^2+y^2)
  have hd : 0<d := Real.sqrt_pos.mpr (by positivity)
  have h2 : d^2=a^2+y^2 := Real.sq_sqrt (by positivity)
  have hn : 0<1-y^2 := by nlinarith [mul_pos (sub_pos.mpr hy1) (by linarith : 0<1+y)]
  have dd : HasDerivAt (fun t : ℝ => √(a^2+t^2)) (y/d) y := by
    have H := (((hasDerivAt_pow 2 y).const_add (a^2)).sqrt (by positivity))
    convert H using 1
    dsimp [d]; field_simp
  have dn : HasDerivAt (fun t : ℝ => log (1-t^2)/2) ((-2*y)/(1-y^2)/2) y := by
    have h := (((hasDerivAt_pow 2 y).const_sub 1).log hn.ne').div_const 2
    simpa [Function.comp_def] using h
  have du := (((dd.const_add q).log (by positivity)).sub dn)
  have dt := ((((dd.add ((hasDerivAt_id y).const_mul q)).log (show d+q*y ≠ 0 by positivity)).sub_const (log a)).sub dn)
  have H := dt.sub ((du.sub_const (log (q+a))).div (hasDerivAt_id y) hy.ne')
  apply H.congr_deriv
  let t := (y/d+q)/(d+q*y)-(-2*y)/(1-y^2)/2
  let u := y/d/(q+d)-(-2*y)/(1-y^2)/2
  have hc : y*t-u = y*(-d^2+q^2+y^2-1)/((q+d)*(d+q*y)*(y+1)) := by
    dsimp [t,u]
    field_simp
    ring
  have hrel : -d^2+q^2+y^2-1=0 := by linarith
  have htu : t*y=u := by rw [hrel,mul_zero,zero_div] at hc; linarith
  simp only [Pi.add_apply,Pi.sub_apply,id_eq,mul_one]
  change t-(u*y-(Utip a q y-log (q+a)))/y^2 = (Utip a q y-log (q+a))/y^2
  rw [← htu]
  generalize Utip a q y-log (q+a) = w
  field_simp
  ring

/-- Exact coefficient in the tangent bound, with the two logarithmic endpoint
limits and the improper integral evaluated from the actual potential. -/
theorem tip_integral {a q : ℝ} (ha : 0<a) (hq : 0<q) (hsq : q^2=1+a^2) :
    (∫ y in (0:ℝ)..1, (Utip a q y-log (q+a))/y^2) = log (q+a)-log a := by
  let P := tipPrimitive a q
  have p0 : P 0=0 := by simp [P,tipPrimitive,Ttip,Real.sqrt_sq ha.le]
  have d1 : √(a^2+1)=q := by
    rw [show a^2+1=q^2 by linarith,Real.sqrt_sq hq.le]
  have p1 : P 1=log (q+a)-log a := by
    simp [P,tipPrimitive,Ttip,Utip,d1]
  have up : Utip a q 0=log (q+a) := by simp [Utip,Real.sqrt_sq ha.le]
  have uder : HasDerivAt (Utip a q) 0 0 := by
    have ds : HasDerivAt (fun t : ℝ => √(a^2+t^2)) 0 0 := by
      simpa using (((hasDerivAt_pow 2 (0:ℝ)).const_add (a^2)).sqrt (by positivity))
    have dn := (((hasDerivAt_pow 2 (0:ℝ)).const_sub 1).log (by norm_num)).div_const 2
    change HasDerivAt ((fun y : ℝ => log (q+√(a^2+y^2))) - fun t : ℝ => log (1-t^2)/2) 0 0
    simpa using (((ds.const_add q).log (by positivity)).sub dn)
  have c0 : ContinuousAt P 0 := by
    have hT : ContinuousAt (Ttip a q) 0 := by
      unfold Ttip
      fun_prop (disch := first | positivity | simp [Real.sqrt_sq ha.le,ha.ne'])
    have hd : Tendsto (fun y : ℝ => (Utip a q y-log (q+a))/y) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [up,zero_add,smul_eq_mul,div_eq_mul_inv,mul_comm] using uder.tendsto_slope_zero
    have lim : Tendsto P (𝓝[≠] 0) (𝓝 (P 0)) := by
      have h0 : Ttip a q 0=0 := by simp [Ttip,Real.sqrt_sq ha.le]
      have hh := (hT.tendsto.mono_left nhdsWithin_le_nhds).sub hd
      rw [h0, sub_zero] at hh
      rw [p0]
      exact hh
    simpa only [Function.update_eq_self] using (continuousAt_update_same.mpr lim)
  have c1 : ContinuousAt P 1 := by
    let g := fun y : ℝ => log (√(a^2+y^2)+q*y)-log a -
      (log (q+√(a^2+y^2))-log (q+a))/y +
      ((1-y^2)*log (1-y^2))/(2*y*(1+y))
    have mulLog : Continuous (fun y : ℝ => (1-y^2)*log (1-y^2)) :=
      Real.continuous_mul_log.comp (by fun_prop : Continuous (fun y : ℝ => 1-y^2))
    have cg : ContinuousAt g 1 := by
      unfold g
      fun_prop (disch := first | positivity | norm_num)
    apply cg.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (by norm_num : (0:ℝ)<1)] with y hy
    have hden : 1+y≠0 := by linarith
    dsimp [P,g,tipPrimitive,Ttip,Utip]
    field_simp
    ring
  have deriv (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) := tip_der ha hq hsq ht.1 ht.2
  have cp : ContinuousOn P (Icc 0 1) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h|ht0
    · simpa only [← h] using c0.continuousWithinAt
    rcases eq_or_lt_of_le ht.2 with h|ht1
    · simpa only [h] using c1.continuousWithinAt
    exact (deriv t ⟨ht0,ht1⟩).continuousAt.continuousWithinAt
  have pos (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : 0 ≤ (Utip a q t-log (q+a))/t^2 := by
    have hden : 0<1-t^2 := by nlinarith [mul_pos (sub_pos.mpr ht.2) (by linarith [ht.1] : 0<1+t)]
    have hs : a ≤ √(a^2+t^2) := by
      have := Real.sq_sqrt (by positivity : 0≤a^2+t^2)
      nlinarith [sq_nonneg t,Real.sqrt_nonneg (a^2+t^2)]
    have hl := Real.log_le_log (by linarith : 0<q+a) (show q+a≤q+√(a^2+t^2) by linarith)
    have hn := Real.log_nonpos hden.le (by nlinarith [sq_nonneg t])
    unfold Utip
    exact div_nonneg (by linarith) (sq_nonneg _)
  have ci : ContinuousOn P (uIcc (0:ℝ) 1) := by simpa using cp
  have hi : IntervalIntegrable (fun t => (Utip a q t-log (q+a))/t^2) volume 0 1 :=
    intervalIntegral.intervalIntegrable_deriv_of_nonneg ci (by simpa using deriv) (by simpa using pos)
  simpa [p0,p1] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f:=P) zero_le_one cp deriv hi

end ModularTwelve
