import CuspNonprincipal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace ModularTwelve
open Real Filter Set
open scoped Topology

noncomputable def cuspLogCoefficient := log (196608*π)+log (1+128*tailCoefficient)+9
noncomputable def arithmeticRadiusCoefficient := 4*max 1 ((cuspLogCoefficient/(2*lossConstant))^(2/3:ℝ))

private theorem seal_logs {A l : ℝ} (hA : exp 1≤A) (hl : 1/A≤l) :
    log (196608*π*A^5)+log (1+128*tailCoefficient*A^2/l)+1≤cuspLogCoefficient*log A := by
  have ap := (exp_pos 1).trans_le hA
  have a1 := (Real.one_le_exp zero_le_one).trans hA
  have log1 : 1≤log A := by simpa using log_le_log (exp_pos _) hA
  have lp := (one_div_pos.mpr ap).trans_le hl
  have inv : 1/l≤A := by apply (div_le_iff₀ lp).mpr; linarith only [(div_le_iff₀ ap).1 hl,mul_comm l A]
  have U := tail_coefficient_pos
  have k1 : 1≤196608*π := by linarith [Real.two_le_pi]
  have k2 : 1≤1+128*tailCoefficient := by linarith
  have B : 1+128*tailCoefficient*A^2/l≤(1+128*tailCoefficient)*A^3 := by
    have h := mul_le_mul_of_nonneg_left inv (by positivity : 0≤128*tailCoefficient*A^2)
    rw [show 128*tailCoefficient*A^2/l=(128*tailCoefficient*A^2)*(1/l) by ring]
    nlinarith only [h,one_le_pow₀ a1 (n:=3)]
  have h := log_le_log (by positivity) B
  rw [Real.log_mul (by positivity) (pow_ne_zero _ ap.ne'),Real.log_pow] at h
  rw [Real.log_mul (by positivity) (pow_ne_zero _ ap.ne'),Real.log_pow]
  dsimp only [cuspLogCoefficient]
  linarith only [h,log1,mul_le_mul_of_nonneg_left log1 (log_nonneg k1),
    mul_le_mul_of_nonneg_left log1 (log_nonneg k2)]

private theorem radius_from_power {A l : ℝ} (hA : exp 1≤A) (lp : 0<l)
    (h : l≤1/A ∨ A*lossConstant*(2*l)*√l≤cuspLogCoefficient*log A) :
    4*l≤arithmeticRadiusCoefficient*(log A/A)^(2/3:ℝ) := by
  have ap := (exp_pos _).trans_le hA
  have a1 := (one_le_exp zero_le_one).trans hA
  have log1 : 1≤log A := by simpa using log_le_log (exp_pos _) hA
  have u0 : 0≤log A/A := div_nonneg (zero_le_one.trans log1) ap.le
  let K := cuspLogCoefficient/(2*lossConstant)
  have LC := loss_constant_pos
  have U := tail_coefficient_pos
  have kp : 0≤K := by
    apply div_nonneg _ (by positivity)
    unfold cuspLogCoefficient
    linarith only [log_nonneg (show 1≤196608*π by linarith [Real.two_le_pi]),log_nonneg (show 1≤1+128*tailCoefficient by linarith)]
  change 4*l≤4*max 1 (K^(2/3:ℝ))*(log A/A)^(2/3:ℝ)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rcases h with low|bound
  · have b : 1/A≤(1/A)^(2/3:ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
        (one_div_pos.mpr ap) ((div_le_one ap).2 a1) (by norm_num : (2/3:ℝ)≤1)
    exact (low.trans b).trans ((Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right log1 ap.le)
      (by norm_num : (0:ℝ)≤2/3)).trans (le_mul_of_one_le_left (Real.rpow_nonneg u0 _) (le_max_left _ _)))
  · have q : l*√l≤K*(log A/A) := by
      rw [show K*(log A/A)=(cuspLogCoefficient*log A)/(2*lossConstant*A) by dsimp [K]; ring]
      exact (le_div_iff₀ (by positivity)).mpr (by linarith only [bound])
    have e : l^(3/2:ℝ)=l*√l := by rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add lp,Real.rpow_one,Real.sqrt_eq_rpow]
    rw [←e] at q
    have pow := Real.rpow_le_rpow (Real.rpow_nonneg lp.le _) q (show (0:ℝ)≤2/3 by norm_num)
    rw [←Real.rpow_mul lp.le,show (3/2:ℝ)*(2/3)=1 by norm_num,Real.rpow_one,Real.mul_rpow kp u0] at pow
    exact pow.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg u0 _))

theorem cusp_large_scale : ∀ᶠ A : ℝ in atTop,exp 1≤A ∧ 4*exp 2≤A ∧
    A*exp (-(A*criticalSlit/4))≤radialConstant/128 ∧
    cuspLogCoefficient*log A<√A*criticalSlit/4 := by
  let b := criticalSlit/4
  have bp : 0<b := div_pos critical_slit_value.1 (by norm_num)
  have arg : Tendsto (fun A : ℝ => A*b) atTop atTop := tendsto_id.atTop_mul_const bp
  have dec := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp arg).div_const b
  have dec' : Tendsto (fun A : ℝ => A*exp (-(A*criticalSlit/4))) atTop (𝓝 0) := by
    simp only [zero_div] at dec
    apply dec.congr
    intro A
    dsimp [Function.comp_def,b]
    rw [show A*(criticalSlit/4)=A*criticalSlit/4 by ring]
    field_simp [critical_slit_value.1.ne']
  have lg := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero.const_mul cuspLogCoefficient
  simp only [mul_zero,←Real.sqrt_eq_rpow] at lg
  filter_upwards [eventually_ge_atTop (exp 1),eventually_ge_atTop (4*exp 2),
    dec'.eventually_lt_const (show 0<radialConstant/128 by have := radial_constant_pos; positivity),
    lg.eventually_lt_const bp] with A aa bb cc dd
  have ap := (exp_pos _).trans_le aa
  refine ⟨aa,bb,cc.le,?_⟩
  change cuspLogCoefficient*(log A/√A)<b at dd
  rw [←mul_div_assoc] at dd
  linarith only [(div_lt_iff₀ (sqrt_pos.mpr ap)).1 dd,show b*√A=√A*criticalSlit/4 by dsimp [b]; ring]

/-- Both physical alternatives give the original radius exponent, uniformly even for
denominators up to twice the square root of the Fourier scale. -/
theorem cusp_radius_dichotomy {A r : ℝ} (hA : exp 1≤A)
    (growth : cuspLogCoefficient*log A<√A*criticalSlit/4)
    (hr : criticalSlit/2≤r) (hr1 : r<criticalSlit)
    (alternative : let l := (criticalSlit-r)/4
      A*lossConstant*(2*l)*√l≤log (196608*π*A^5)+log (1+2*tailCoefficient*√A/l)+1 ∨
      ∃ q : ℝ,2≤q ∧ q≤2*√A ∧ (A/q)*r≤log (8*A)+log (1+128*tailCoefficient*A^2/l)+1) :
    criticalSlit-r≤arithmeticRadiusCoefficient*(log A/A)^(2/3:ℝ) := by
  let l := (criticalSlit-r)/4
  have lp : 0<l := div_pos (sub_pos.mpr hr1) (by norm_num)
  have ap := (exp_pos _).trans_le hA
  have a1 := (one_le_exp zero_le_one).trans hA
  have U := tail_coefficient_pos
  suffices H : 4*l≤arithmeticRadiusCoefficient*(log A/A)^(2/3:ℝ) by rwa [show 4*l=criticalSlit-r by dsimp [l]; ring] at H
  apply radius_from_power hA lp
  by_cases h : l≤1/A
  · exact Or.inl h
  right
  have bound := seal_logs hA (le_of_not_ge h)
  rcases alternative with h|⟨q,hq,qs,b⟩
  · have sa : √A≤A := Real.sqrt_le_iff.mpr ⟨ap.le,by nlinarith only [mul_nonneg ap.le (sub_nonneg.mpr a1)]⟩
    have coef : 2*tailCoefficient*√A≤128*tailCoefficient*A^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left sa U.le,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a1 ap.le) U.le,
        mul_nonneg U.le ap.le]
    have monot := Real.log_le_log (by positivity : 0<1+2*tailCoefficient*√A/l)
      (add_le_add (le_refl (1:ℝ)) (div_le_div_of_nonneg_right coef lp.le))
    exact h.trans ((add_le_add (add_le_add (le_refl _) monot) (le_refl _)).trans bound)
  · have qp : 0<q := by linarith
    have qlow : √A/2≤A/q := (le_div_iff₀ qp).2 (by
      nlinarith only [mul_le_mul_of_nonneg_left qs (sqrt_nonneg A),sq_sqrt ap.le])
    have bot := mul_le_mul qlow hr ((half_pos critical_slit_value.1).le) (div_nonneg ap.le qp.le)
    have t : A≤A^5 := by simpa only [pow_one] using pow_le_pow_right₀ a1 (by norm_num : 1≤5)
    have m := log_le_log (by positivity : 0<8*A) (show 8*A≤196608*π*A^5 by
      nlinarith only [mul_le_mul_of_nonneg_right Real.two_le_pi (pow_nonneg ap.le 5),t,ap])
    change A/q*r≤log (8*A)+log (1+128*tailCoefficient*A^2/l)+1 at b
    exfalso; linarith only [b,bot,m,bound,growth]
end ModularTwelve
