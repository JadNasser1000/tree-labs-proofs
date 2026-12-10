import TrialEndpoint

namespace ModularTwelve

open Filter
open scoped Topology ENNReal

/-- Theorem 4(2), allowing the applicable period bound to vary with the charge. -/
theorem cusp_slope_of_period_alternatives (P : ℝ → CuspLattice)
    (period : ∀ᶠ c : ℝ in atTop,
      ENNReal.ofReal ((P c).L : ℝ) ≤ cuspGap (P c) c ∨
      ((P c).L : ℝ) ≤ (c - 1) / 12) :
    Tendsto (fun c : ℝ => c / (cuspGap (P c) c).toReal) atTop (𝓝 slopeConstant) := by
  apply cusp_slope_from_radial Cut.physical_radial_trials
  filter_upwards [arithmetic_gap_lower_at_tested_period, arithmetic_gap_lower, period]
    with c optimized low fits
  rcases fits with h | h
  · exact optimized (P c) h
  · apply low (P c)
    linarith

end ModularTwelve
