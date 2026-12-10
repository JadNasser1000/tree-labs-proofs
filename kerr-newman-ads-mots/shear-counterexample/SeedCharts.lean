import AnalyticInput
import Mathlib.Tactic.FinCases

/-! Route B seed: the unit round sphere in either stereographic chart.
`h` is the round metric `4 δ/(1+|z|²)²`. The seed is time symmetric and
non-rotating: the extrinsic curvature, the normal connection and the
magnetic flux density vanish, and the electric flux density is the constant 2,
so that with Λ = −3 the charge saturates `Q² = b²(1−Λb²)` at `b = 1`. -/
noncomputable section
namespace Treelabs.SeedCharts
open Treelabs.Cauchy Treelabs.Nagumo
set_option maxHeartbeats 1600000
abbrev I := Fin 2
abbrev Tensor := I → I → ℂ
def embed (y : I → ℝ) : Point := fun i => y i
def t (z : Point) := z 0 ^ 2 + z 1 ^ 2
def b (z : Point) := 1+t z
def latitude (north : Bool) (z : Point) :=
  (if north then (1:ℂ) else -1) * (1-t z)/b z
def ident (i j : I) : ℂ := if i=j then 1 else 0
def metric (p : Cylinder) (i j : I) := 4/(b p.2)^2*ident i j
def h (z : Point) := metric (0,z)
def det (a : Tensor) := a 0 0*a 1 1-a 0 1*a 1 0
def inverse (a : Tensor) (i j : I) := (if i=j then (if i=0 then a 1 1 else a 0 0)
  else -a i j)/det a
def tr2 (f : I → ℂ) := f 0 + f 1
def prod2 (a b : Tensor) (i j : I) := tr2 fun k => a i k*b k j

theorem center_data (y : I → ℝ) : b (embed y) ≠ 0 := by
  let u := y 0^2 + y 1^2
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hb : 0 < 1+u := by linarith
  have ht : t (embed y) = (u:ℂ) := by simp [t,embed,u]
  simp only [b,ht]
  exact_mod_cast hb.ne'

theorem regular_seed_determinant (z : Point) :
    det (h z) = (4/(b z)^2)^2 := by
  simp [det,h,metric,ident]
  ring

theorem metric_analytic (y : I → ℝ) (i j : I) :
    AnalyticAt ℂ (fun p => metric p i j) (0,embed y) := by
  have hb := center_data y
  have hz (k : I) : AnalyticAt ℂ (fun p : Cylinder => p.2 k) (0,embed y) :=
    ((ContinuousLinearMap.proj k : Point →L[ℂ] ℂ).analyticAt _).comp
      ((ContinuousLinearMap.snd ℂ ℂ Point).analyticAt _)
  have ht : AnalyticAt ℂ (fun p : Cylinder => t p.2) (0,embed y) := by unfold t; fun_prop
  have ha : AnalyticAt ℂ (fun p : Cylinder => b p.2) (0,embed y) := by unfold b; fun_prop
  have hn : b (embed y)^2 ≠ 0 := pow_ne_zero _ hb
  unfold metric
  fun_prop (disch := assumption)
end Treelabs.SeedCharts
