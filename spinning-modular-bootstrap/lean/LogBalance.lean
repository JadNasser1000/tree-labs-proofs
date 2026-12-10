import PoissonLog

namespace ModularTwelve
open Real Filter Set MeasureTheory
open scoped Topology

noncomputable def wallLog (y : ℝ) := log (1-y^2)
noncomputable def tailLog (y : ℝ) := wallLog y - 2*log y

theorem wallLog_int (l r : ℝ) : IntervalIntegrable wallLog volume l r :=
  (analyticOnNhd_const.sub (analyticOnNhd_id.pow 2)).meromorphicOn.intervalIntegrable_log

private theorem tail_int : IntervalIntegrable tailLog volume 0 1 :=
  (wallLog_int 0 1).sub (analyticOnNhd_id.meromorphicOn.intervalIntegrable_log.const_mul 2)

theorem wallLog_tip_int : IntervalIntegrable (fun y => wallLog y/y^2) volume 0 1 := by
  let h : ℝ := 1/2
  have near : IntervalIntegrable (fun y => wallLog y/y^2) volume 0 h := by
    apply (intervalIntegrable_const (c := (2:ℝ))).mono_fun' (by apply Measurable.aestronglyMeasurable; unfold wallLog; fun_prop)
    apply ae_restrict_of_forall_mem measurableSet_uIoc
    intro y hy
    have hy' : y ∈ Ioc 0 (1/2:ℝ) := by simpa [h] using hy
    have hy0 := hy'.1
    have hy1 := hy'.2
    have hy2 : y^2 ≤ 1/4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hy1) (show 0≤1/2+y by linarith)]
    have hp : 0 < 1-y^2 := by linarith
    have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at hl
    have hneg := Real.log_nonpos hp.le (by nlinarith [sq_nonneg y])
    change ‖log (1-y^2)/y^2‖ ≤ 2
    rw [Real.norm_eq_abs, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg y))]
    change -(log (1-y^2)/y^2) ≤ 2
    rw [← neg_div, div_le_iff₀ (by positivity)]
    have e : (1-y^2)⁻¹-1 = y^2/(1-y^2) := by field_simp; ring
    rw [e] at hl
    exact hl.trans ((div_le_iff₀ hp).2 (by nlinarith [mul_nonneg (sq_nonneg y) (show 0 ≤ 1-2*y^2 by linarith)]))
  have far : IntervalIntegrable (fun y => wallLog y/y^2) volume h 1 := by
    simp only [div_eq_mul_inv]
    apply (wallLog_int h 1).mul_continuousOn
    intro y hy
    have hh : (1/2:ℝ) ≤ y := by
      rw [uIcc_of_le (show h ≤ 1 by norm_num [h])] at hy
      exact hy.1
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  exact near.trans far

/-- The two terms that survive the compact Cauchy subtraction have equal integrals. -/
theorem compact_log_balance :
    (∫ y in (0:ℝ)..1, tailLog y) + (∫ y in (0:ℝ)..1, wallLog y/y^2) = 0 := by
  let R := fun y : ℝ => y*wallLog y-wallLog y/y-2*(y*log y)
  have r0 : R 0=0 := by simp [R]
  have r1 : R 1=0 := by simp [R]
  have der (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) :
      HasDerivAt R (tailLog y+wallLog y/y^2) y := by
    have hp := hy.1
    have hn : 0 < 1-y^2 := by nlinarith [mul_pos (sub_pos.mpr hy.2) (show 0<1+y by linarith)]
    have hd : HasDerivAt wallLog ((-2*y)/(1-y^2)) y := by
      unfold wallLog
      simpa using (((hasDerivAt_pow 2 y).const_sub 1).log hn.ne')
    apply ((((hasDerivAt_id y).mul hd).sub (hd.div (hasDerivAt_id y) hp.ne')).sub
      (((hasDerivAt_id y).mul (Real.hasDerivAt_log hp.ne')).const_mul 2)).congr_deriv
    simp only [id_eq,one_mul,tailLog]
    field_simp
    ring
  have c0 : ContinuousAt R 0 := by
    have hd : HasDerivAt wallLog 0 0 := by
      unfold wallLog
      simpa using (((hasDerivAt_pow 2 (0:ℝ)).const_sub 1).log (by norm_num))
    have dv : Tendsto (fun y : ℝ => wallLog y/y) (𝓝[≠] 0) (𝓝 0) := by
      simpa [wallLog,smul_eq_mul,div_eq_mul_inv,mul_comm] using hd.tendsto_slope_zero
    have l : Tendsto R (𝓝[≠] 0) (𝓝 (R 0)) := by
      have hc := ((continuousAt_id.mul hd.continuousAt).tendsto.mono_left nhdsWithin_le_nhds).sub dv
      have hm := (continuousAt_const (y := (2:ℝ))).mul (Real.continuous_mul_log.continuousAt (x := (0:ℝ)))
      simpa [R,wallLog] using hc.sub (hm.tendsto.mono_left nhdsWithin_le_nhds)
    simpa only [Function.update_eq_self] using (continuousAt_update_same.mpr l)
  have c1 : ContinuousAt R 1 := by
    let g := fun y : ℝ => -((1-y^2)*log (1-y^2))/y-2*(y*log y)
    have cm : Continuous (fun y : ℝ => (1-y^2)*log (1-y^2)) :=
      Real.continuous_mul_log.comp (by fun_prop : Continuous (fun y : ℝ => 1-y^2))
    have cg : ContinuousAt g 1 := by dsimp [g]; fun_prop (disch := norm_num)
    apply cg.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (show (0:ℝ)<1 by norm_num)] with y hy
    dsimp [g,R,wallLog]
    field_simp
    ring
  have cp : ContinuousOn R (Icc 0 1) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h|ht0
    · simpa only [← h] using c0.continuousWithinAt
    rcases eq_or_lt_of_le ht.2 with h|ht1
    · simpa only [h] using c1.continuousWithinAt
    exact (der t ⟨ht0,ht1⟩).continuousAt.continuousWithinAt
  rw [← intervalIntegral.integral_add tail_int wallLog_tip_int,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one cp der (tail_int.add wallLog_tip_int),
    r0,r1,sub_zero]

/-- The logarithm contribution to the subcritical comparison, including its tip correction. -/
theorem logarithmic_comparison {b : ℝ} (hb : 0<b) (hb1 : b≤1) :
    (∫ y in (0:ℝ)..1, wallLog y/(b^2+y^2)) -
    (∫ y in (0:ℝ)..1, wallLog y/y^2) ≤ π/(2*b)*log (1+b^2) := by
  let w := fun y : ℝ => y^2/(1+b^2*y^2)
  have wc : Continuous w := by dsimp [w]; fun_prop (disch := first | positivity | intro y; positivity)
  have wi := tail_int.continuousOn_mul wc.continuousOn
  have sign : (∫ y in (0:ℝ)..1,w y*tailLog y) ≤ 0 := by
    simpa [w,tailLog,wallLog,Real.log_pow] using potential_tail_nonpos hb.le hb1
  have dec : (∫ y in (0:ℝ)..1,tailLog y*(b/(1+b^2*y^2))) =
      b*((∫ y in (0:ℝ)..1,tailLog y)-b^2*(∫ y in (0:ℝ)..1,w y*tailLog y)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub tail_int (wi.const_mul _),
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp [w]
    have hp : 0<1+b^2*y^2 := by positivity
    field_simp
    ring
  have fst : (∫ y in (0:ℝ)..1,wallLog y*(b/(b^2+y^2))) =
      b*(∫ y in (0:ℝ)..1,wallLog y/(b^2+y^2)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    ring
  have hc := cauchy_log_quadratic hb
  change (∫ y in (0:ℝ)..1,wallLog y*(b/(b^2+y^2))) +
    (∫ y in (0:ℝ)..1,tailLog y*(b/(1+b^2*y^2))) = _ at hc
  rw [fst,dec] at hc
  have hk := compact_log_balance
  have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) sign
  rw [show π/(2*b)*log (1+b^2) = (π/2*log (1+b^2))/b by ring,
    le_div_iff₀ hb,←hc]
  nlinarith only [hk, mul_nonpos_of_nonneg_of_nonpos hb.le this,
    congrArg (fun z : ℝ => b*z) hk]

end ModularTwelve
