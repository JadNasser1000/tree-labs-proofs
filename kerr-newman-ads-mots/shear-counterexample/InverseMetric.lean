import TimeGauge

noncomputable section
namespace Treelabs.TimeGauge
open Treelabs.Directions Treelabs.TimeChart Treelabs.EvolutionProgram Treelabs.TimeEvolution
open Treelabs.SeedTime Treelabs.SeedCharts Treelabs.MaxwellEvolution Metric Filter
open Treelabs.ConstraintUniqueness (Generated)
open scoped Topology
set_option maxHeartbeats 2300000
private def err (U : Fields) (ij : Axis × Axis) (p : Event) :=
  prod3 (fun a b => U (.metric a b) p) (fun a b => U (.inv a b) p) ij.1 ij.2 - delta3 ij.1 ij.2
private def coefF (U : Fields) (k j : Axis) (p : Event) :=
  -2 * prod3 (fun a b => U (.second a b) p) (fun a b => U (.inv a b) p) k j
private def vv (V K : Axis → Axis → ℂ) (i j : Axis) :=
  (-2:ℂ) * tri fun a => tri fun b => V i a * K a b * V b j
private theorem algebra (M V K : Axis → Axis → ℂ) (i j : Axis) :
    tri (fun a => 2*K i a*V a j+M i a*vv V K a j) =
      tri (fun a => (-2*prod3 K V a j)*(prod3 M V i a-delta3 i a)) := by
  fin_cases i <;> simp [vv,prod3,tri,delta3] <;> ring

private theorem transport (U : Fields) (p : Event) (h : ∀ a, AnalyticAt ℂ (U a) p)
    (e : ∀ i, time (U i) p = Treelabs.EinsteinEvolution.evaluate (fun j z => U j (p.1,z))
        (Treelabs.EinsteinEvolution.rhs (-3) i) p.2) (i j : Axis) :
    time (err U (i,j)) p = tri (fun a => coefF U a j p * err U (i,a) p) := by
  let M := fun a b => U (.metric a b) p
  let V := fun a b => U (.inv a b) p
  let K := fun a b => U (.second a b) p
  have hm (i j : Axis) : time (U (.metric i j)) p = (2:ℂ)*K i j := by
    simpa only [Complex.ofReal_ofNat] using (show time _ p = ((2:ℝ):ℂ)*K i j from e _)
  have hv (i j : Axis) : time (U (.inv i j)) p = vv V K i j := by
    exact (e _).trans (by change ((-2:ℝ):ℂ)*_ = (-2:ℂ)*_; push_cast; rfl)
  have pair (a : Axis) : HasDerivAt (fun t => U (.metric i a) (t,p.2)*U (.inv a j) (t,p.2))
      (2*K i a*V a j+M i a*vv V K a j) p.1 :=
    ((time_line _ (h (.metric i a))).congr_deriv (hm i a)).mul
      ((time_line _ (h (.inv a j))).congr_deriv (hv a j))
  have hd := (((pair 0).add (pair 1)).add (pair 2)).sub_const (delta3 i j)
  have alg := algebra M V K i j
  have g (a : Axis) := (h (.metric i a)).mul (h (.inv a j))
  have an : AnalyticAt ℂ (err U (i,j)) p := (((g 0).add (g 1)).add (g 2)).sub analyticAt_const
  exact ((time_line p an).unique hd).trans alg

/-- The inverse components used by the evolver are the actual inverse of
the spatial metric on a neighborhood of every seed chart center. -/
theorem seed_metric_inverse (n : Bool) (y : I → ℝ) :
    let U := solution (-3) (initial n y)
    ∀ᶠ p : Event in 𝓝 0, ∀ i j, prod3 (fun a b => U (.metric a b) p)
      (fun a b => U (.inv a b) p) i j = delta3 i j := by
  let ini := initial n y
  let U := solution (-3) ini
  obtain ⟨init,eqn⟩ := solution_equations (-3) ini (initial_analytic n y)
  obtain ⟨R,hR,hEq⟩ := Metric.mem_nhds_iff.mp eqn
  obtain ⟨S,hS,hI⟩ := Metric.mem_nhds_iff.mp (initial_inverse n y)
  let r := min R S
  have hr : 0 < r := lt_min hR hS
  have H (p : Event) (hp : p ∈ ball 0 r) := hEq ((ball_subset_ball (min_le_left ..)) hp)
  have hf (p : Event) (hp : p ∈ ball 0 r) (i j k : Axis) : AnalyticAt ℂ (coefF U i j) p := by
    have A (a) := ((H p hp).1 (.second i a)).mul ((H p hp).1 (.inv a j))
    exact analyticAt_const.mul (((A 0).add (A 1)).add (A 2))
  have hC (ij : Axis × Axis) : Treelabs.ConstraintUniqueness.Hol r (err U ij) := by
    intro p hp; have A (a) := ((H p hp).1 (.metric ij.1 a)).mul ((H p hp).1 (.inv a ij.2))
    exact (((A 0).add (A 1)).add (A 2)).sub analyticAt_const
  have hzero (ij : Axis × Axis) (z : Point) (hz : ‖z‖ < r) : err U ij (0,z) = 0 := by
    have hh := hI (by simpa using hz.trans_le (min_le_right ..) : z ∈ ball 0 S) ij.1 ij.2
    have h0 (i) : U i (0,z) = ini i z := init i z
    simp only [err,h0]; exact sub_eq_zero.mpr hh
  have gen (ij : Axis × Axis) : Generated r (err U) (time (err U ij)) := by
    have term (a : Axis) : Generated r (err U) (coefF U a ij.2 * err U (ij.1,a)) :=
      Generated.mul _ (fun p hp => hf p hp _ _ 0) (.gen _)
    apply Generated.equal (((term 0).add (term 1)).add (term 2))
    intro p hp; exact (transport U p (H p hp).1 (H p hp).2 ij.1 ij.2).symm
  have result := Treelabs.ConstraintUniqueness.propagate r hr (err U) hC hzero gen
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with p hp i j
  exact sub_eq_zero.mp (result (i,j) p hp)
end Treelabs.TimeGauge
