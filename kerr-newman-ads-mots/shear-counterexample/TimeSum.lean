import TimeMajorant
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum

noncomputable section
namespace Treelabs.TimeEvolution
open TimeChart EvolutionProgram Metric
open Treelabs.Nagumo (weight weight_pos weight_convolution weight_step)
set_option maxHeartbeats 2000000

private theorem weighted (n o : Nat) (ho : o ≤ 1) :
    weight n * ((n:ℝ)+1)^o ≤ 1 := by
  have h : ((n:ℝ)+1)^o ≤ ((n:ℝ)+1)^1 :=
    pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) ho
  apply le_trans (mul_le_mul_of_nonneg_left h (weight_pos n).le)
  unfold weight
  rw [pow_one]; field_simp; nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- Bounds on the smaller angular ball. A single geometric sequence works
for all points in this ball and all normal orders. -/
theorem interior_estimate {R r L A : ℝ} {o n : Nat} {f : Field}
    (hr : 0 < r) (hR : 2*r ≤ R) (hL : 0 ≤ L) (hA : 0 ≤ A) (ho : o ≤ 1)
    (hf : Control R L A n o f) (z : Point) (hz : ‖z‖ ≤ r) :
    ‖f z‖ ≤ (A/r^o)*(L/r)^n := by
  have hzR : ‖z‖ < R := by linarith
  have hδ : r ≤ TimeChart.delta R z := by unfold TimeChart.delta; linarith
  have hbound := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hδ (n+o))
    (norm_nonneg (f z))).trans (hf.2 z hzR)
  have hw := weighted n o ho
  have hh : ‖f z‖ * r^(n+o) ≤ A*L^n := by
    apply hbound.trans
    unfold scale
    nlinarith [mul_le_mul_of_nonneg_left hw (mul_nonneg hA (pow_nonneg hL n))]
  rw [div_pow,div_mul_div_comm]
  apply (le_div_iff₀ (by positivity)).2
  simpa only [pow_add,mul_comm (r^o) (r^n)] using hh

theorem interior_derivative {R r L A : ℝ} {n : Nat} {f : Field}
    (hr : 0 < r) (hR : 2*r ≤ R) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hf : Control R L A n 0 f) (z : Point) (hz : ‖z‖ ≤ r) :
    ‖fderiv ℂ f z‖ ≤ (2*Real.exp 1*A/r)*(L/r)^n := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  have b : Bound R n (A*scale L n 0) f := by simpa using hf.2
  have hs : 0 ≤ A * scale L n 0 := by
    unfold scale; have := weight_pos n; positivity
  have hd := directional_bound R _ n v hv f hf.1 hs b
  have hc : Control R L (2*Real.exp 1*A) n 1 (fun y => fderiv ℂ f y v) := by
    refine ⟨fun y hy => ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (hf.1 y hy).fderiv,?_⟩
    convert hd using 1
    unfold scale; ring
  simpa using interior_estimate hr hR hL (by positivity) (by decide : 1 ≤ 1) hc z hz

def total (F : Nat → Field) (t : ℂ) (z : Point) := ∑' n, t^n * F n z

private theorem geom (q : ℝ) (hq : 0 ≤ q) (h : q < 1) (C : ℝ) :
    Summable (fun n : Nat => C*q^n) :=
  (summable_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs,abs_of_nonneg hq])).mul_left C

private theorem term_bound {r L A : ℝ} {o n : Nat} {z : Point} {t : ℂ} {f : Field}
    (h : ‖f z‖ ≤ (A/r^o)*(L/r)^n) :
    ‖t^n * f z‖ ≤ (A/r^o)*(‖t‖*(L/r))^n := by
  rw [norm_mul,norm_pow,mul_pow]
  calc
    _ ≤ ‖t‖^n*((A/r^o)*(L/r)^n) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

theorem series_norm_summable {R r L A : ℝ} {o : Nat} {F : Nat → Field}
    (hr : 0 < r) (hR : 2*r ≤ R) (hL : 0 ≤ L) (hA : 0 ≤ A) (ho : o ≤ 1)
    (hf : ∀ n, Control R L A n o (F n)) (t : ℂ) (ht : ‖t‖*(L/r) < 1)
    (z : Point) (hz : ‖z‖ ≤ r) : Summable (fun n => ‖t^n*F n z‖) := by
  exact (geom _ (by positivity) ht _).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => term_bound (interior_estimate hr hR hL hA ho (hf n) z hz))

/-- Angular Fréchet differentiation commutes with normal summation on the
open smaller chart. The derivative majorant was derived from the coefficient
bound and Cauchy's integral estimate. -/
theorem angular_sum {R r L A : ℝ} {F : Nat → Field}
    (hr : 0 < r) (hR : 2*r ≤ R) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hf : ∀ n, Control R L A n 0 (F n)) (t : ℂ) (ht : ‖t‖*(L/r) < 1)
    (z : Point) (hz : ‖z‖ < r) :
    HasFDerivAt (total F t) (∑' n, t^n • fderiv ℂ (F n) z) z := by
  have unif (n : Nat) (y : Point) (hy : y ∈ ball 0 r) :
      ‖t^n • fderiv ℂ (F n) y‖ ≤ (2*Real.exp 1*A/r)*(‖t‖*(L/r))^n := by
    have h := interior_derivative hr hR hL hA (hf n) y
      (by simpa using (Metric.mem_ball.mp hy).le)
    rw [norm_smul,norm_pow,mul_pow]
    calc
      _ ≤ ‖t‖^n*((2*Real.exp 1*A/r)*(L/r)^n) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  unfold total
  apply hasFDerivAt_tsum_of_isPreconnected (𝕜 := ℂ)
    (f := fun n y => t^n * F n y) (f' := fun n y => t^n • fderiv ℂ (F n) y) (geom _ (by positivity) ht _) isOpen_ball
    (convex_ball (0:Point) r).isPreconnected (s := ball 0 r) (x₀ := 0)
  · intro n y hy
    have hy' : ‖y‖ < r := by simpa using hy
    have hym : y ∈ ball (0:Point) R := by simp; linarith
    exact ((hf n).1 y hym).differentiableAt.hasFDerivAt.const_smul (t^n)
  · exact unif
  · exact mem_ball_self hr
  · exact (series_norm_summable hr hR hL hA (by decide) hf t ht 0 (by simpa using hr.le)).of_norm
  · simpa using hz

end Treelabs.TimeEvolution
