import RationalCusps
import PeriodWindow

namespace ModularTwelve
open Real Filter
open scoped Topology ENNReal

/-- Manuscript lower bound for the complete reduced rational grid with a growing cutoff.
Both the constant and the onset are uniform in Q, for each fixed epsilon. -/
theorem full_rational_gap_lower {ε : ℝ} (he : 0<ε) : ∀ᶠ c : ℝ in atTop,∀ Q : ℕ,1≤Q →
    (Q:ℝ)≤(1-ε)*log c →
    ENNReal.ofReal ((c-1)/slopeConstant-cuspGapCoefficient*c^(1/3:ℝ)*(log (Q*c))^(2/3:ℝ))
      ≤cuspGap (fullRationalLattice Q) c := by
  filter_upwards [logarithmic_period_window he,arithmetic_gap_lower,eventually_ge_atTop (1:ℝ)] with c size lower hc
  intro Q hQ bound
  have L := lower (fullRationalLattice Q) (size Q bound)
  apply le_trans (ENNReal.ofReal_le_ofReal ?_) L
  have q1 : (1:ℝ)≤Q := by exact_mod_cast hQ
  have cp := zero_lt_one.trans_le hc
  have bigger := log_le_log cp (le_mul_of_one_le_left cp.le q1)
  have m := rpow_le_rpow (log_nonneg hc) bigger (by norm_num : (0:ℝ)≤2/3)
  have t := critical_slit_value.1
  have k0 : 0≤cuspGapCoefficient := by
    unfold cuspGapCoefficient arithmeticRadiusCoefficient
    exact mul_nonneg ((show 0≤4*criticalSlit by positivity).trans (le_max_right _ _))
      (mul_nonneg (by norm_num) ((by norm_num : (0:ℝ)≤1).trans (le_max_left _ _)))
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left m (mul_nonneg k0 (rpow_nonneg cp.le _))) _

/-- The two advertised limits, on the explicitly constructed reduced cusp system. -/
theorem original_slopes_of_projected_estimates (h : ProjectedEstimates) {ε : ℝ} (he : 0<ε)
    (Q : ℝ → ℕ) (depth : ∀ᶠ c : ℝ in atTop,(Q c:ℝ)≤(1-ε)*log c) :
    Tendsto (fun c : ℝ => c/(continuousSpinGap c).toReal) atTop (𝓝 slopeConstant) ∧
    Tendsto (fun c : ℝ => c/(cuspGap (fullRationalLattice (Q c)) c).toReal) atTop (𝓝 slopeConstant) := by
  refine ⟨continuous_spin_slope_of_projected_estimates h,arithmetic_slope_of_projected_estimates h _ ?_⟩
  filter_upwards [depth,logarithmic_period_window he] with c bound size
  exact size (Q c) bound

theorem fixed_rational_slope_of_projected_estimates (h : ProjectedEstimates) (Q : ℕ) :
    Tendsto (fun c : ℝ => c/(cuspGap (fullRationalLattice Q) c).toReal) atTop (𝓝 slopeConstant) := by
  apply arithmetic_slope_of_projected_estimates h (fun _ => fullRationalLattice Q)
  filter_upwards [eventually_ge_atTop (12*(Nat.lcmUpto Q:ℝ)+1)] with c hc
  change (Nat.lcmUpto Q:ℝ)≤_
  linarith

theorem rational_slope_at_optimized_period (h : ProjectedEstimates) (Q : ℝ → ℕ)
    (period : ∀ᶠ c : ℝ in atTop,ENNReal.ofReal (Nat.lcmUpto (Q c):ℝ)≤cuspGap (fullRationalLattice (Q c)) c) :
    Tendsto (fun c : ℝ => c/(cuspGap (fullRationalLattice (Q c)) c).toReal) atTop (𝓝 slopeConstant) :=
  arithmetic_slope_at_tested_period h _ period
end ModularTwelve

