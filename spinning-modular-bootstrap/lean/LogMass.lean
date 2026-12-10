import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace ModularTwelve
open MeasureTheory Real Set Filter
open scoped Topology

/-- Limiting paired factor at displacement s from the observation point. -/
noncomputable def limitingSitePair (s : ℝ) :=
  ((1-exp (-π*|s|))/(1+exp (-π*|s|)))^2

private theorem odd_basel : HasSum (fun n : ℕ => 1/(2*(n:ℝ)+1)^2) (π^2/8) := by
  let f := fun n : ℕ => (1:ℝ)/(n:ℝ)^2
  have total : HasSum f (π^2/6) := hasSum_zeta_two
  have even : HasSum (fun n : ℕ => f (2*n)) ((1/4)*(π^2/6)) := by
    apply (total.mul_left (1/4:ℝ)).congr_fun
    intro n
    dsimp [f]; push_cast; rw [mul_pow,mul_comm _ ((n:ℝ)^2),div_mul_eq_div_div]; ring
  have inj : Function.Injective (fun n : ℕ => 2*n+1) := fun n m h => by dsimp only at h; omega
  have odd := (total.summable.comp_injective inj).hasSum
  have unique := total.unique (even.even_add_odd odd)
  change π^2/6=(1/4)*(π^2/6)+∑' n : ℕ,f (2*n+1) at unique
  change HasSum (fun n : ℕ => f (2*n+1)) (∑' n : ℕ,f (2*n+1)) at odd
  have val : (∑' n : ℕ,f (2*n+1))=π^2/8 := by linarith only [unique]
  rw [val] at odd
  simpa [f] using odd

/-- The real limiting pair has total negative logarithmic mass exactly π. -/
theorem limiting_pair_log_mass : (∫ s : ℝ, -log (limitingSitePair s))=π := by
  let F (n : ℕ) (s : ℝ) := (4/(2*(n:ℝ)+1))*exp ((-π*(2*(n:ℝ)+1))*s)
  let funR (s : ℝ) := -log (((1-exp (-π*s))/(1+exp (-π*s)))^2)
  have calcSum (s : ℝ) (sp : 0<s) : HasSum (fun n => F n s) (funR s) := by
    let z := exp (-π*s)
    have zp : 0<z := exp_pos _
    have z1 : z<1 := exp_lt_one_iff.mpr (by nlinarith only [mul_pos pi_pos sp])
    have h := (hasSum_log_sub_log_of_abs_lt_one (show |z|<1 by rwa [abs_of_pos zp])).mul_left 2
    have hv : 2*(log (1+z)-log (1-z))=funR s := by
      change _= -log (((1-z)/(1+z))^2)
      rw [Real.log_pow,Real.log_div (sub_pos.mpr z1).ne' (by positivity)]
      ring
    rw [←hv]
    apply h.congr_fun
    intro n
    change F n s=2*(2*(1/(2*(n:ℝ)+1))*exp (-π*s)^(2*n+1))
    rw [←Real.exp_nat_mul]
    dsimp [F]; push_cast; ring_nf
  have pos (n : ℕ) : 0<(2*(n:ℝ)+1) := by positivity
  have fi (n : ℕ) : IntegrableOn (F n) (Ioi 0) := (integrableOn_exp_mul_Ioi (mul_neg_of_neg_of_pos (neg_lt_zero.mpr pi_pos) (pos n)) 0).const_mul _
  have vals (n : ℕ) : (∫ s in Ioi (0:ℝ),F n s)=(4/π)*(1/(2*(n:ℝ)+1)^2) := by
    dsimp [F]; rw [integral_const_mul,integral_exp_mul_Ioi (mul_neg_of_neg_of_pos (neg_lt_zero.mpr pi_pos) (pos n))]
    rw [mul_zero,exp_zero]; field_simp
  have S := odd_basel.mul_left (4/π)
  have normF (n : ℕ) (s : ℝ) : ‖F n s‖=F n s := by rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [F]; positivity)]
  have i := integral_tsum_of_summable_integral_norm (μ:=volume.restrict (Ioi 0)) fi (by simp_rw [normF,vals]; exact S.summable)
  simp_rw [vals] at i
  rw [S.tsum_eq] at i
  have eq := setIntegral_congr_fun (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi
    (f:=fun s : ℝ => ∑' n : ℕ,F n s) (g:=funR) (fun s hs => (calcSum s hs).tsum_eq)
  rw [eq] at i
  change (∫ s : ℝ,funR |s|)=π
  rw [integral_comp_abs,←i]
  field_simp; norm_num
end ModularTwelve

