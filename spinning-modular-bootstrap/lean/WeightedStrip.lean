import Logarithm
import StripJensen

namespace ModularTwelve
open Real Complex Set Filter MeasureTheory
open scoped ENNReal

private theorem weighted_log (z : ℂ) {W : ℝ} (hW : 0 ≤ W) :
    ENNReal.ofReal (Real.log W) ≤ logLoss z + ENNReal.ofReal (Real.log (1+‖z‖*W)) := by
  by_cases hz : z=0
  · simp [logLoss,hz]
  by_cases hw : W=0
  · simp [hw]
  have hw0 : 0 < W := lt_of_le_of_ne hW (Ne.symm hw)
  have hU := mul_pos (norm_pos_iff.mpr hz) hw0
  have h := Real.log_le_log hU (show ‖z‖*W ≤ 1+‖z‖*W by linarith)
  rw [Real.log_mul (norm_pos_iff.mpr hz).ne' hw] at h
  have hh := ENNReal.ofReal_le_ofReal (show Real.log W ≤ -Real.log ‖z‖ + Real.log (1+‖z‖*W) by linarith)
  simp only [logLoss,hz,↓reduceIte]
  exact hh.trans ENNReal.ofReal_add_le

/-- Averaged Jensen for a bounded even holomorphic function of the original strip and
any measurable nonnegative physical weight. It includes the full unbounded slits,
the singular density, the conformal boundary transfer and genuine boundary zeros. -/
theorem weighted_strip_average {g : ℂ → ℂ} (ha : AnalyticOnNhd ℂ g unitStrip)
    (he : ∀ z ∈ unitStrip, g (-z)=g z) (hM : ∀ z ∈ unitStrip, ‖g z‖ ≤ 1)
    {m : ℝ} (hm : 0≤m) (a b : ℝ) (W : ℝ → ℝ) (hW : Measurable W) (hw : ∀ x, 0 ≤ W x)
    (T : ℝ) (hT : 1≤T) :
    (∫⁻ s in Icc a b, ∫⁻ x, ENNReal.ofReal (Real.log (W x))*slitDensity m s x) ≤
      logLoss (g m)*volume (Icc a b) + ENNReal.ofReal (Real.log T)*volume (Icc a b) +
      ENNReal.ofReal (1/T)*(∫⁻ x : ℝ, ENNReal.ofReal (‖g (x : ℂ)‖*W x)) := by
  let U := fun x : ℝ => ‖g (x : ℂ)‖*W x
  let L := fun x : ℝ => logLoss (g x)
  let P := fun s : ℝ => ∫⁻ x, ENNReal.ofReal (Real.log (1+U x))*slitDensity m s x
  have gc : Continuous (fun x : ℝ => g (x : ℂ)) := continuous_iff_continuousAt.mpr
    fun x => (ha _ (by simp [unitStrip] : (x:ℂ) ∈ unitStrip)).continuousAt.comp Complex.continuous_ofReal.continuousAt
  have hL : Measurable L := by
    have hl : Measurable logLoss := by
      unfold logLoss
      exact Measurable.ite (measurableSet_singleton (0 : ℂ)) measurable_const (by fun_prop)
    exact hl.comp gc.measurable
  have hu : Measurable U := gc.norm.measurable.mul hW
  have hp (s : ℝ) : (∫⁻ x, L x*slitDensity m s x) ≤ logLoss (g m) := by
    by_cases hms : m<s
    · have hh := normalized_slit_logarithm ha he hM hm hms
      have eq : (fun x => L x*slitDensity m s x) =
          (Ioi s).indicator (fun x : ℝ => L x*ENNReal.ofReal (slitKernel m s x)) := by
        funext x
        by_cases hx : s<x <;> simp [slitDensity,hms,hx]
      rw [eq,lintegral_indicator measurableSet_Ioi]
      exact hh
    · simp [slitDensity,hms]
  have point (s : ℝ) : (∫⁻ x, ENNReal.ofReal (Real.log (W x))*slitDensity m s x) ≤ logLoss (g m)+P s := by
    have hmeas : Measurable (slitDensity m s) := (density_measurable m).comp (measurable_const.prodMk measurable_id)
    calc
      _ ≤ ∫⁻ x, L x*slitDensity m s x + ENNReal.ofReal (Real.log (1+U x))*slitDensity m s x := by
        apply lintegral_mono
        intro x
        simpa only [add_mul] using mul_le_mul_left (weighted_log (g x) (hw x)) (slitDensity m s x)
      _ = (∫⁻ x, L x*slitDensity m s x)+P s := lintegral_add_left (hL.mul hmeas) _
      _ ≤ _ := add_le_add_left (hp s) _
  calc
    _ ≤ ∫⁻ s in Icc a b, logLoss (g m)+P s := lintegral_mono point
    _ = logLoss (g m)*volume (Icc a b)+(∫⁻ s in Icc a b, P s) := by
      rw [lintegral_add_left measurable_const,lintegral_const,Measure.restrict_apply_univ]
    _ ≤ _ := by
      rw [add_assoc]
      exact add_le_add_right (slit_log_average hm a b U hu (fun x => mul_nonneg (norm_nonneg _) (hw x)) T hT) _

end ModularTwelve
