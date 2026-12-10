import SeedCharts
import Program

noncomputable section
namespace Treelabs.SeedCharts
open Treelabs.Nagumo Treelabs.Cauchy
set_option maxHeartbeats 1800000

/-- The prescribed outgoing shear: the trace-free part of `dx ⊗ dx`, with `x`
the latitude. On the unit round sphere this is `½ sin²θ (dθ² − sin²θ dφ²)`. -/
def shear (north : Bool) (z : Point) (i j : I) :=
  let v := fun k => D k (latitude north) z
  v i*v j - tr2 (fun k => tr2 fun l => inverse (h z) k l*v k*v l)*h z i j/2
/-- Time symmetry: the ingoing null second form is minus the outgoing one. -/
def ingoing (z : Point) (i j : I) := -shear true z i j
def areaSecond (north : Bool) (z : Point) (i j : I) :=
  (shear north z i j - ingoing z i j)/(Real.sqrt 2:ℝ)
def extrinsic (north : Bool) (z : Point) (i j : I) :=
  (shear north z i j + ingoing z i j)/(Real.sqrt 2:ℝ)
def trace (a : Tensor) := a 0 0 + a 1 1
def freeVelocity (north : Bool) (z : Point) (i j : I) :=
  let A := prod2 (inverse (h z)) (areaSecond north z)
  A i j - trace A/2*ident i j

def normalConnection (_north : Bool) (_z : Point) (_i : I) : ℂ := 0
def electric (_north : Bool) (_z : Point) : ℂ := 2
def magnetic (_north : Bool) (_z : Point) : ℂ := 0

theorem latitude_flip (z : Point) : latitude false z = -latitude true z := by
  simp [latitude]; ring

theorem D_latitude_flip (k : I) (z : Point) :
    D k (latitude false) z = -D k (latitude true) z := by
  have e : latitude false = fun w => -latitude true w := funext latitude_flip
  simp only [D]
  rw [e]
  change fderiv ℂ (-(latitude true)) z (axis k) = _
  rw [fderiv_neg]; rfl

/-- The shear is quadratic in the latitude gradient, so both charts carry the same tensor field. -/
theorem shear_chart (n : Bool) (z : Point) : shear n z = shear true z := by
  cases n
  · funext i j
    simp only [shear,D_latitude_flip,tr2]
    ring
  · rfl

theorem extrinsic_zero (n : Bool) (z : Point) (i j : I) : extrinsic n z i j = 0 := by
  simp [extrinsic,ingoing,shear_chart n z]

theorem areaSecond_shear (n : Bool) (z : Point) (i j : I) :
    areaSecond n z i j = (Real.sqrt 2:ℝ)*shear true z i j := by
  have hs : (Real.sqrt 2:ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
  have h2 : (Real.sqrt 2:ℂ)*(Real.sqrt 2:ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)
  simp only [areaSecond,ingoing,shear_chart n z]
  field_simp
  linear_combination (-shear true z i j)*h2

private theorem derivative_analytic (i : I) {f : Field} {z : Point} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (D i f) z :=
  ((ContinuousLinearMap.apply ℂ ℂ (axis i)).analyticAt _).comp hf.fderiv

theorem seed_forms_analytic (north : Bool) (y : I → ℝ) :
    let z := embed y
    (∀ i j, AnalyticAt ℂ (fun w => ingoing w i j) z) ∧
    (∀ i j, AnalyticAt ℂ (fun w => shear north w i j) z) ∧
    (∀ i, AnalyticAt ℂ (fun w => normalConnection north w i) z) ∧
    AnalyticAt ℂ (electric north) z ∧ AnalyticAt ℂ (magnetic north) z := by
  dsimp only
  have hb := center_data y
  have hy (i : I) : AnalyticAt ℂ (fun z : Point => z i) (embed y) := (ContinuousLinearMap.proj i : Point →L[ℂ] ℂ).analyticAt _
  have hp : AnalyticAt ℂ (fun w : Point => ((0:ℂ),w)) (embed y) := analyticAt_const.prod analyticAt_id
  have hh (i j : I) : AnalyticAt ℂ (fun w => h w i j) (embed y) := (metric_analytic y i j).comp hp
  have hd : det (h (embed y)) ≠ 0 := by
    rw [regular_seed_determinant]; exact pow_ne_zero _ (div_ne_zero (by norm_num) (pow_ne_zero _ hb))
  have hi (i j : I) : AnalyticAt ℂ (fun w => inverse (h w) i j) (embed y) := by
    unfold inverse det; split_ifs <;> fun_prop (disch := exact hd)
  have ht : AnalyticAt ℂ t (embed y) := ((hy 0).pow 2).add ((hy 1).pow 2)
  have hg : AnalyticAt ℂ b (embed y) := by unfold b; fun_prop
  have hx (n : Bool) : AnalyticAt ℂ (latitude n) (embed y) := by unfold latitude; fun_prop (disch := assumption)
  have hS (n : Bool) (i j : I) : AnalyticAt ℂ (fun w => shear n w i j) (embed y) := by
    have hX (k : I) := derivative_analytic k (hx n)
    have hpair (k : I) : AnalyticAt ℂ (fun w => tr2 fun l => inverse (h w) k l *
        D k (latitude n) w * D l (latitude n) w) (embed y) :=
      (((hi k 0).mul (hX k)).mul (hX 0)).add (((hi k 1).mul (hX k)).mul (hX 1))
    exact ((hX i).mul (hX j)).sub ((((hpair 0).add (hpair 1)).mul (hh i j)).div analyticAt_const (by norm_num))
  refine ⟨fun i j => (hS true i j).neg,hS north,fun _ => analyticAt_const,analyticAt_const,analyticAt_const⟩
end Treelabs.SeedCharts
