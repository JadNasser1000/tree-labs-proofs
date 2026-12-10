import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace ModularTwelve
open Real MeasureTheory Set

noncomputable def chiral (A k t : ℝ) := cosh (A*t) - cosh ((A-k)*t)

theorem chiral_factor (A k t : ℝ) :
    chiral A k t = exp (A*t)/2 * (1-exp (-(2*A-k)*t)) * (1-exp (-k*t)) := by
  unfold chiral
  rw [cosh_eq, cosh_eq]
  ring_nf
  simp only [← exp_add]
  ring_nf

theorem chiral_lower {A k t d : ℝ} (hk : k ≤ A) (ht : 0 ≤ t)
    (hd : 0 ≤ d) (hkd : d ≤ k*t) :
    (1-exp (-d))^2/2 * exp (A*t) ≤ chiral A k t := by
  rw [chiral_factor]
  have h1 : 1-exp (-d) ≤ 1-exp (-(2*A-k)*t) := by
    have hh := mul_nonneg (sub_nonneg.mpr hk) ht
    have hl : -(2*A-k)*t ≤ -d := by nlinarith
    linarith [Real.exp_le_exp.mpr hl]
  have h2 : 1-exp (-d) ≤ 1-exp (-k*t) := by
    have hl : -k*t ≤ -d := by linarith
    linarith [Real.exp_le_exp.mpr hl]
  have hd0 : 0 ≤ 1-exp (-d) := by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd)]
  have hp := mul_le_mul h1 h2 hd0 (hd0.trans h1)
  nlinarith only [mul_le_mul_of_nonneg_left hp (exp_pos (A*t)).le]

noncomputable def angular (A k t p : ℝ) :=
  chiral A k (t*(cos p-sin p)) * chiral A k (t*(cos p+sin p))

/-- Lower bound integrated on the physical diagonal sector. The absolute gap parameter d
can be fixed once k*t/2 stays bounded below on the exterior. -/
theorem angular_sector (A k t d : ℝ) (hA : 0 ≤ A) (hk : 0 ≤ k) (hkA : k ≤ A)
    (ht : 0 ≤ t) (hd : 0 ≤ d) (hdt : d ≤ k*t/2) :
    let b := 1/(4*√(1+A*t))
    b*((1-exp (-d))^2/2)^2 * exp (2*A*t-1) ≤
      ∫ p in (0:ℝ)..b, angular A k t p := by
  let b := 1/(4*√(1+A*t))
  let c := (1-exp (-d))^2/2
  have hat := mul_nonneg hA ht
  have hs : 1 ≤ √(1+A*t) := by rw [Real.one_le_sqrt]; linarith
  have hb : 0 < b := by dsimp [b]; positivity
  have hb4 : b ≤ 1/4 := by dsimp [b]; gcongr; linarith
  have cc : 0 ≤ c := by dsimp [c]; positivity
  have step (p : ℝ) (hp : p ∈ Icc 0 b) :
      c^2 * exp (2*A*t-1) ≤ angular A k t p := by
    have hp0 := hp.1
    have hp4 := hp.2.trans hb4
    have hps : |sin p| ≤ p := by simpa [abs_of_nonneg hp0] using (abs_sin_le_abs (x:=p))
    have hcos := one_sub_sq_div_two_le_cos (x:=p)
    have small : p^2 ≤ 1/16 := by nlinarith [mul_nonneg (sub_nonneg.mpr hp4) (by linarith : 0 ≤ 1/4+p)]
    have hm : 1/2 ≤ cos p - sin p := by linarith [(abs_le.mp hps).2]
    have hh : 1/2 ≤ cos p + sin p := by linarith [(abs_le.mp hps).1]
    have htm := mul_le_mul_of_nonneg_left hm ht
    have hth := mul_le_mul_of_nonneg_left hh ht
    have hL := chiral_lower hkA (by nlinarith only [htm,ht] : 0 ≤ t*(cos p-sin p)) hd
      (by nlinarith only [mul_le_mul_of_nonneg_left htm hk,hdt] : d ≤ k*(t*(cos p-sin p)))
    have hR := chiral_lower hkA (by nlinarith only [hth,ht] : 0 ≤ t*(cos p+sin p)) hd
      (by nlinarith only [mul_le_mul_of_nonneg_left hth hk,hdt] : d ≤ k*(t*(cos p+sin p)))
    have hrad : p*(4*√(1+A*t)) ≤ 1 := (le_div_iff₀ (by positivity)).1 hp.2
    have hrad0 : 0 ≤ p*(4*√(1+A*t)) := by positivity
    have hsquare := pow_le_pow_left₀ hrad0 hrad 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsquare
    have he : 2*A*t-1 ≤ A*(t*(cos p-sin p)) + A*(t*(cos p+sin p)) := by
      nlinarith only [mul_le_mul_of_nonneg_left hcos hat, hsquare, sq_nonneg p, mul_nonneg hat (sq_nonneg p)]
    have both := mul_le_mul hL hR (mul_nonneg cc (exp_pos _).le)
      ((mul_nonneg cc (exp_pos _).le).trans hL)
    change _ ≤ chiral _ _ _ * chiral _ _ _
    refine le_trans ?_ both
    change c^2*exp _ ≤ (c*exp _)*(c*exp _)
    rw [mul_mul_mul_comm, ← exp_add, ← sq]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (sq_nonneg _)
  have hc : Continuous (angular A k t) := by unfold angular chiral; fun_prop
  have hh := intervalIntegral.integral_mono_on (μ:=volume) hb.le
    (intervalIntegrable_const (c := c^2*exp (2*A*t-1))) (hc.intervalIntegrable _ _) step
  simpa [intervalIntegral.integral_const, mul_assoc, mul_left_comm, mul_comm, smul_eq_mul, b,c] using hh

end ModularTwelve
