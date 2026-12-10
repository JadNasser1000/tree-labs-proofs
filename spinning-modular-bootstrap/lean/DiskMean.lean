import Mathlib.Analysis.Complex.JensenFormula

namespace ModularTwelve
open Real Set Complex Metric Filter Function MeasureTheory MeromorphicOn
open scoped Topology

/-- Submean inequality on every strictly interior conformal disk. -/
theorem disk_log_submean {g : ℂ → ℂ} {z : ℂ} {R : ℝ} (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g (closedBall z R)) (hz : g z ≠ 0) :
    Real.log ‖g z‖ ≤ circleAverage (fun u => Real.log ‖g u‖) z R := by
  have hg' : AnalyticOnNhd ℂ g (closedBall z |R|) := by simpa [abs_of_pos hR]
  rw [hg'.circleAverage_log_norm hz]
  apply le_add_of_nonneg_left
  apply finsum_nonneg
  intro u
  by_cases hu : u ∈ closedBall z |R|
  · by_cases heq : u=z
    · simp [heq]
    · have hn : 0 < ‖z-u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm heq))
      have hle : ‖z-u‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, abs_of_pos hR] using hu
      apply mul_nonneg
      · exact_mod_cast hg'.divisor_nonneg u
      · apply Real.log_nonneg
        rwa [← div_eq_mul_inv, le_div_iff₀ hn, one_mul]
  · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem, hu]

end ModularTwelve
