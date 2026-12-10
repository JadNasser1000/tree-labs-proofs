import DiskMean
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace ModularTwelve
open Real Set Complex Metric Filter MeasureTheory
open scoped Topology Interval

noncomputable def clippedLog (z : ℂ) : ℝ := Real.log (max 1 ‖z‖)

private theorem clipped_cont : Continuous clippedLog :=
  (continuous_const.max continuous_norm).log (fun _ => (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne')

private theorem clipped_nonneg (z : ℂ) : 0 ≤ clippedLog z :=
  Real.log_nonneg (le_max_left _ _)

private theorem interior_clipped {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (ball 0 1))
    {R : ℝ} (hR : 0 < R ∧ R < 1) : clippedLog (g 0) ≤ circleAverage (fun z => clippedLog (g z)) 0 R := by
  have hs : sphere (0 : ℂ) |R| ⊆ ball 0 1 := by
    rw [abs_of_pos hR.1]
    exact sphere_subset_closedBall.trans (closedBall_subset_ball hR.2)
  by_cases h : ‖g 0‖ ≤ 1
  · simpa [clippedLog, max_eq_left h] using
      circleAverage_nonneg_of_nonneg (c:=(0:ℂ)) (R:=R) (fun z _ => clipped_nonneg (g z))
  · have h1 : 1 < ‖g 0‖ := lt_of_not_ge h
    rw [clippedLog, max_eq_right h1.le]
    apply (disk_log_submean hR.1 (hg.mono (closedBall_subset_ball hR.2))
      (norm_pos_iff.mp (zero_lt_one.trans h1))).trans
    apply circleAverage_mono ((hg.mono hs).meromorphicOn.circleIntegrable_log_norm)
        (clipped_cont.comp_continuousOn (hg.continuousOn.mono hs)).circleIntegrable'
    intro z _
    by_cases hz : g z = 0
    · simpa [hz] using clipped_nonneg (g z)
    · exact Real.log_le_log (norm_pos_iff.mpr hz) (le_max_right _ _)

/-- Disk exhaustion with almost-everywhere radial traces. Scaling g before clipping permits
an arbitrary positive lower cutoff for its logarithm. No boundary smoothness is required. -/
theorem radial_boundary_submean {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (ball 0 1))
    {M : ℝ} (hM : ∀ z ∈ ball 0 1, ‖g z‖ ≤ M) (r : ℕ → ℝ)
    (hr : ∀ n, 0 < r n ∧ r n < 1) (boundary : ℝ → ℂ)
    (hb : ∀ᵐ θ ∂(volume : Measure ℝ), θ ∈ Ι 0 (2*π) →
      Tendsto (fun n => g (circleMap 0 (r n) θ)) atTop (𝓝 (boundary θ))) :
    clippedLog (g 0) ≤ (2*π)⁻¹ * ∫ θ in 0..2*π, clippedLog (boundary θ) := by
  let F := fun (n : ℕ) (θ : ℝ) => clippedLog (g (circleMap 0 (r n) θ))
  have hs (n : ℕ) : sphere (0 : ℂ) |r n| ⊆ ball 0 1 := by
    rw [abs_of_pos (hr n).1]
    exact sphere_subset_closedBall.trans (closedBall_subset_ball (hr n).2)
  have fc (n : ℕ) : Continuous (F n) :=
    (clipped_cont.comp_continuousOn (hg.continuousOn.mono (hs n))).comp_continuous
      (continuous_circleMap _ _) (circleMap_mem_sphere' _ _)
  have lim := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure ℝ)) (F := F) (f := fun θ => clippedLog (boundary θ))
    (fun _ => Real.log (max 1 M))
    (Eventually.of_forall fun n => (fc n).aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun θ _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (clipped_nonneg _)]
      exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
        (max_le_max_left _ (hM _ (hs n (circleMap_mem_sphere' _ _ _)))))
    intervalIntegrable_const
    (hb.mono fun θ hθ hI => clipped_cont.continuousAt.tendsto.comp (hθ hI))
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds (tendsto_const_nhds.mul lim)
  intro n
  change clippedLog (g 0) ≤ circleAverage (fun z => clippedLog (g z)) 0 (r n)
  exact interior_clipped hg (hr n)

/-- Boundary values on a measurable set of angles suffice; the strip supremum
controls the rest of the circle. -/
theorem radial_sector_submean {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (ball 0 1))
    {M : ℝ} (hM : ∀ z ∈ ball 0 1, ‖g z‖ ≤ M) (r : ℕ → ℝ)
    (hr : ∀ n, 0 < r n ∧ r n < 1) (S : Set ℝ) [DecidablePred (· ∈ S)] (hS : MeasurableSet S)
    (B : ℝ → ℂ) (hb : ∀ᵐ θ ∂(volume : Measure ℝ), θ ∈ Ι 0 (2*π) → θ ∈ S →
      Tendsto (fun n => g (circleMap 0 (r n) θ)) atTop (𝓝 (B θ))) :
    clippedLog (g 0) ≤ (2*π)⁻¹ * ∫ θ in 0..2*π,
      S.piecewise (fun t => clippedLog (B t)) (fun _ => Real.log (max 1 M)) θ := by
  let K := Real.log (max 1 M)
  have hk : 0 ≤ K := Real.log_nonneg (le_max_left _ _)
  let F := fun (n : ℕ) (θ : ℝ) => clippedLog (g (circleMap 0 (r n) θ))
  let V := fun n => S.piecewise (F n) (fun _ => K)
  have hs (n : ℕ) : sphere (0 : ℂ) |r n| ⊆ ball 0 1 := by
    rw [abs_of_pos (hr n).1]
    exact sphere_subset_closedBall.trans (closedBall_subset_ball (hr n).2)
  have fc (n : ℕ) : Continuous (F n) :=
    (clipped_cont.comp_continuousOn (hg.continuousOn.mono (hs n))).comp_continuous
      (continuous_circleMap _ _) (circleMap_mem_sphere' _ _)
  have fbound (n : ℕ) (θ : ℝ) : F n θ ≤ K := Real.log_le_log
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (max_le_max_left _ (hM _ (hs n (circleMap_mem_sphere' _ _ _))))
  have lim := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (l := (atTop : Filter ℕ)) (μ := (volume : Measure ℝ)) (F := V)
    (f := S.piecewise (fun t => clippedLog (B t)) (fun _ => K)) (fun _ => K)
    (Eventually.of_forall fun n => ((fc n).measurable.piecewise hS measurable_const).aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun θ _ => by
      by_cases ht : θ ∈ S
      · rw [show V n θ = F n θ by simp [V,ht], Real.norm_eq_abs, abs_of_nonneg (clipped_nonneg _)]
        exact fbound n θ
      · simp [V, ht, abs_of_nonneg hk])
    intervalIntegrable_const
    (hb.mono fun θ hθ hI => by
      by_cases ht : θ ∈ S
      · simpa [V, F, ht, Function.comp_def] using clipped_cont.continuousAt.tendsto.comp (hθ hI ht)
      · simp [V,ht])
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds (tendsto_const_nhds.mul lim)
  intro n
  apply (interior_clipped hg (hr n)).trans
  change (2*π)⁻¹ * (∫ θ in 0..2*π, F n θ) ≤ (2*π)⁻¹ * (∫ θ in 0..2*π, V n θ)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hFi := (fc n).intervalIntegrable (μ:=volume) 0 (2*π)
  apply intervalIntegral.integral_mono_on Real.two_pi_pos.le hFi
  · rw [intervalIntegrable_iff]
    apply Integrable.piecewise hS.nullMeasurableSet
    · exact (intervalIntegrable_iff.mp hFi).integrable.integrableOn
    · exact (intervalIntegrable_iff.mp (intervalIntegrable_const (μ:=volume) (a:=0) (b:=2*π) (c:=K))).integrable.integrableOn
  · intro θ _
    by_cases ht : θ ∈ S <;> simp [V, ht, fbound]

end ModularTwelve
