import Continuum
import SlitKernel

namespace ModularTwelve
open MeasureTheory Set Filter
open scoped ENNReal

/-- Moving slit kernel, including its geometric support. -/
noncomputable def slitDensity (m s x : ℝ) : ℝ≥0∞ :=
  if m < s ∧ s < x then ENNReal.ofReal (slitKernel m s x) else 0

theorem density_measurable (m : ℝ) : Measurable (Function.uncurry (slitDensity m)) := by
  change Measurable (fun p : ℝ × ℝ => if m < p.1 ∧ p.1 < p.2 then
    ENNReal.ofReal (slitKernel m p.1 p.2) else 0)
  apply Measurable.ite
  · exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd)
  · unfold slitKernel; fun_prop
  · fun_prop

theorem slit_column_bound {m : ℝ} (hm : 0 ≤ m) (x : ℝ) :
    (∫⁻ s, slitDensity m s x) ≤ 1 := by
  have hind : (fun s => slitDensity m s x) =
      (Ioo m x).indicator (fun s => ENNReal.ofReal (slitKernel m s x)) := by
    funext s
    by_cases hs : s ∈ Ioo m x
    · simp [slitDensity, hs, Set.indicator_of_mem, hs.1, hs.2]
    · simp [slitDensity, (show ¬(m<s ∧ s<x) from hs)]
  rw [hind, lintegral_indicator measurableSet_Ioo]
  by_cases hmx : m < x
  · obtain ⟨hint,hle⟩ := slit_mass hm hmx
    have hpos : 0 ≤ᵐ[volume.restrict (Ioo m x)] (fun s => slitKernel m s x) := by
      apply ae_restrict_of_forall_mem measurableSet_Ioo
      intro s _
      unfold slitKernel
      have hu : Real.cosh (Real.pi*m) < Real.cosh (Real.pi*x) := by
        rw [Real.cosh_lt_cosh, abs_of_nonneg (mul_nonneg Real.pi_pos.le hm),
          abs_of_nonneg (mul_nonneg Real.pi_pos.le (hm.trans hmx.le))]
        exact mul_lt_mul_of_pos_left hmx Real.pi_pos
      positivity
    rw [← ofReal_integral_eq_lintegral_ofReal (hint.1.mono Ioo_subset_Ioc_self le_rfl) hpos]
    rw [intervalIntegral.integral_of_le hmx.le, integral_Ioc_eq_integral_Ioo] at hle
    exact_mod_cast (ENNReal.ofReal_le_ofReal hle)
  · simp [Ioo_eq_empty_of_le (le_of_not_gt hmx)]

/-- The moving-slit average against any nonnegative boundary modulus. Dividing by the
interval length yields the continuum estimate used inside Jensen. -/
theorem moving_slit_integral {m : ℝ} (hm : 0 ≤ m) (a b : ℝ) (U : ℝ → ℝ≥0∞)
    (hU : Measurable U) :
    (∫⁻ s in Icc a b, ∫⁻ x, U x * slitDensity m s x) ≤ ∫⁻ x, U x := by
  have hK (x : ℝ) : (∫⁻ s in Icc a b, slitDensity m s x) ≤ 1 :=
    (setLIntegral_le_lintegral _ _).trans (slit_column_bound hm x)
  simpa only [one_mul] using averaged_boundary_mass (volume.restrict (Icc a b)) volume
    (slitDensity m) U 1 (density_measurable m) hU hK

end ModularTwelve
