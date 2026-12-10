import CardySlice

namespace ModularTwelve
open Real Set MeasureTheory
open scoped ENNReal

noncomputable def radiusCoefficient : ℝ :=
  4 * max 1 (((log 3600+log 6145+7)/(2*lossConstant))^(2/3:ℝ))

private theorem radius_algebra {A l : ℝ} (hA : exp 1≤A) (hl : 0<l)
    (H : A*lossConstant*(2*l)*√l ≤ log (3600*A)+log (1+6144/l^5)+1) :
    4*l ≤ radiusCoefficient*(log A/A)^(2/3:ℝ) := by
  have hA0 := (exp_pos _).trans_le hA
  have hA1 : 1≤A := (Real.one_le_exp (by norm_num : (0:ℝ)≤1)).trans hA
  have hlog : 1≤log A := by simpa using Real.log_le_log (exp_pos _) hA
  have hlog0 : 0≤log A := by linarith
  let K := log 3600+log 6145+7
  let C := K/(2*lossConstant)
  have lc := loss_constant_pos
  have h3600 : 0≤log 3600 := Real.log_nonneg (by norm_num)
  have h6145 : 0≤log 6145 := Real.log_nonneg (by norm_num)
  have hK : 0<K := by dsimp [K]; linarith
  have hC : 0≤C := by dsimp [C]; positivity
  let u := log A/A
  have hu : 0≤u := div_nonneg hlog0 hA0.le
  change 4*l ≤ 4*max 1 (C^(2/3:ℝ))*u^(2/3:ℝ)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  by_cases hsmall : l≤1/A
  · have hu1 : 1/A≤u := div_le_div_of_nonneg_right hlog hA0.le
    have hsmall' : 1/A ≤ (1/A)^(2/3:ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
        (one_div_pos.mpr hA0) ((div_le_one hA0).2 hA1) (by norm_num : (2/3:ℝ)≤1)
    have p := (hsmall.trans hsmall').trans (Real.rpow_le_rpow (by positivity) hu1 (by norm_num))
    exact p.trans (le_mul_of_one_le_left (Real.rpow_nonneg hu _) (le_max_left _ _))
  have hlA := (div_le_iff₀ hl).2 (show 1≤A*l by linarith only [(div_lt_iff₀ hA0).1 (lt_of_not_ge hsmall)])
  have hp := pow_le_pow_left₀ (show (0:ℝ)≤1/l by positivity) hlA 5
  have hpow := pow_le_pow_left₀ zero_le_one hA1 5
  norm_num only [one_pow] at hpow
  have ht : 1+6144/l^5 ≤ 6145*A^5 := by
    have he : 6144/l^5=6144*(1/l)^5 := by ring
    rw [he]
    linarith only [hp,hpow]
  have hlogT := Real.log_le_log (show 0<1+6144/l^5 by positivity) ht
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ hA0.ne'),Real.log_pow] at hlogT
  rw [Real.log_mul (by norm_num) hA0.ne'] at H
  have bl : l*√l ≤ C*u := by
    have eq : C*u=(K*log A)/(2*lossConstant*A) := by dsimp [C,u]; ring
    rw [eq]
    apply (le_div_iff₀ (by positivity)).2
    dsimp [K]
    linarith only [H,hlogT,hlog, mul_nonneg h3600 (sub_nonneg.mpr hlog),
      mul_nonneg h6145 (sub_nonneg.mpr hlog)]
  have e : l^(3/2:ℝ)=l*√l := by
    rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hl,Real.rpow_one,Real.sqrt_eq_rpow]
  rw [←e] at bl
  have pp := Real.rpow_le_rpow (Real.rpow_nonneg hl.le _) bl (show (0:ℝ)≤2/3 by norm_num)
  rw [←Real.rpow_mul hl.le,show (3/2:ℝ)*(2/3)=1 by norm_num,Real.rpow_one,Real.mul_rpow hC hu] at pp
  exact pp.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hu _))

/-- The original radius-error exponent for every analytic Cardy slice with the Fubini
normalization and physical tail and peak estimates. -/
theorem cardy_slice_radius {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g unitStrip)
    (he : ∀ z ∈ unitStrip,g (-z)=g z) {α r m δ : ℝ} (hα : 2≤α)
    (hsup : ∀ z ∈ unitStrip, ‖g z‖≤3600*(4*π*α)) (hm : 0≤m) (hmr : m≤r)
    (hδ : 0≤δ) (hδr : δ≤r) (hr : criticalSlit/2≤r) (hr1 : r<criticalSlit)
    (hpeak : 1≤‖g m‖*exp (2*(4*π*α)*m))
    (hmass : (∫⁻ x in Ioi r,ENNReal.ofReal (‖g (x:ℂ)‖*cardyWeight α δ x)) ≤ 96)
    (hlarge : exp 1 ≤ 4*π*α) :
    criticalSlit-r ≤ radiusCoefficient*(log (4*π*α)/(4*π*α))^(2/3:ℝ) := by
  let A := 4*π*α
  let l := (criticalSlit-r)/4
  have hl : 0<l := div_pos (sub_pos.mpr hr1) (by norm_num)
  have hA1 : 1≤A := (Real.one_le_exp (by norm_num : (0:ℝ)≤1)).trans hlarge
  have H := cardy_slice_barrier hg he hα (B:=3600*A) (by linarith) (E:=96) (by norm_num)
    hsup hm hmr hδ hδr hr hr1 hpeak (by simpa using hmass)
  change A*lossConstant*(2*l)*√l ≤ log (3600*A)+log (1+(64*96)/l^5)+1 at H
  norm_num only [show (64:ℝ)*96=6144 by norm_num] at H
  simpa only [l,mul_div_cancel₀ _ (by norm_num : (4:ℝ)≠0),show 4*((criticalSlit-r)/4)=criticalSlit-r by ring]
    using radius_algebra hlarge hl H

end ModularTwelve
