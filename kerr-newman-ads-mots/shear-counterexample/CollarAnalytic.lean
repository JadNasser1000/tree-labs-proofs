import Collar
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
namespace Treelabs.Collar
open Expr
/-- Analyticity in the angular coordinates of all prescribed coefficients
appearing in one expression at one point of an angular chart. -/
def analyticInputs (y : Chart) : Expr → Prop
  | .known f => ∀ n, AnalyticAt ℝ (f n) y
  | .var _ => True
  | .add a b | .mul a b => analyticInputs y a ∧ analyticInputs y b
  | .neg a | .dx _ a => analyticInputs y a

theorem coefficient_angular_analytic (P : Expr) (U : History) (n : Nat) (y : Chart)
    (hP : analyticInputs y P) (hU : ∀ k ≤ n, ∀ s, AnalyticAt ℝ (U k s) y) :
    AnalyticAt ℝ (coeff P U n) y := by
  induction P generalizing n with
  | known f => exact hP n
  | var s => exact hU n le_rfl s
  | add a b ha hb => exact (ha n hP.1 hU).add (hb n hP.2 hU)
  | neg a ha => exact (ha n hP hU).neg
  | mul a b ha hb =>
    apply Finset.analyticAt_fun_sum
    intro k hk
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    exact (ha k hP.1 (fun j hj => hU j (hj.trans hkn))).mul
      (hb (n-k) hP.2 (fun j hj => hU j (hj.trans (Nat.sub_le _ _))))
  | dx i a ha =>
    let eval := ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1:ℝ) : Chart)
    exact (eval.analyticAt _).comp (ha n hP hU).fderiv

theorem formal_solution_angular_analytic (d : Background) (initial : Data) (U : History)
    (h : Solves (rhs d) initial U) (y : Chart)
    (hd : ∀ i, analyticInputs y (rhs d i)) (h0 : ∀ i, AnalyticAt ℝ (initial i) y)
    (n : Nat) (i : Slot) : AnalyticAt ℝ (U n i) y := by
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    cases n with
    | zero => rw [h.1]; exact h0 i
    | succ n =>
      have hcoef := coefficient_angular_analytic (rhs d i) U n y (hd i)
        (fun k hk s => ih k (Nat.lt_succ_of_le hk) s)
      have hn : (n:ℝ)+1 ≠ 0 := by positivity
      have he : U (n+1) i = fun z => coeff (rhs d i) U n z / ((n:ℝ)+1) := by
        funext z
        apply (eq_div_iff hn).2
        rw [mul_comm,h.2]
      rw [he]
      exact hcoef.div analyticAt_const hn

/-- A scalar geometric majorant suffices for convergence in the normal
variable. A proof of this bound, uniform on a smaller angular chart, is the
missing Cauchy–Kovalevskaya estimate. -/
theorem converges_under_majorant (U : History) (y : Chart) (i : Slot) (M q s : ℝ)
    (hq : 0 ≤ q) (hs : |s| * q < 1) (h : ∀ n, |U n i y| ≤ M*q^n) :
    Summable (fun n => U n i y * s^n) := by
  have hgeom : ‖(|s| * q)‖ < 1 := by rwa [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg s) hq)]
  apply Summable.of_norm_bounded ((summable_geometric_of_norm_lt_one hgeom).mul_left M)
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_pow]
  calc
    |U n i y| * |s|^n ≤ (M*q^n)*|s|^n := mul_le_mul_of_nonneg_right (h n) (by positivity)
    _ = M*(|s| * q)^n := by rw [mul_pow]; ring
end Treelabs.Collar
