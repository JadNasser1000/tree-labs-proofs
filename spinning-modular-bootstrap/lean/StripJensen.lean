import MovingSlit
import SlitRow

namespace ModularTwelve
open MeasureTheory Real Set Filter
open scoped ENNReal

theorem slit_row_bound {m : ℝ} (hm : 0 ≤ m) (s : ℝ) :
    (∫⁻ x, slitDensity m s x) ≤ 1 := by
  by_cases hms : m < s
  · let M := rowMajorant (cosh (π*m)) (cosh (π*s))
    obtain ⟨hi,hv⟩ := row_majorant_mass hm hms
    have he : (fun x => slitDensity m s x) =
        (Ioi s).indicator (fun x => ENNReal.ofReal (slitKernel m s x)) := by
      funext x
      by_cases hx : s < x <;> simp [slitDensity, hms, hx]
    rw [he, lintegral_indicator measurableSet_Ioi]
    calc
      _ ≤ ∫⁻ x in Ioi s, ENNReal.ofReal (M x) := by
        apply setLIntegral_mono' measurableSet_Ioi
        intro x hx
        exact ENNReal.ofReal_le_ofReal (row_dom hm hms hx)
      _ = 1 := by
        have hn : 0 ≤ᵐ[volume.restrict (Ioi s)] M := by
          apply ae_restrict_of_forall_mem measurableSet_Ioi
          intro x hx
          have hy : cosh (π*m) < cosh (π*x) := by
            rw [cosh_lt_cosh, abs_of_nonneg (mul_nonneg pi_pos.le hm),
              abs_of_nonneg (mul_nonneg pi_pos.le (hm.trans (hms.trans hx).le))]
            exact mul_lt_mul_of_pos_left (hms.trans hx) pi_pos
          have hsin := sinh_nonneg_iff.mpr (mul_nonneg pi_pos.le (hm.trans (hms.trans hx).le))
          unfold M rowMajorant
          positivity
        rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
        simpa [M] using congrArg ENNReal.ofReal hv
  · simp [slitDensity, hms]

/-- Averaged logarithmic estimate for the explicit harmonic measure on the unbounded
moving slits. Taking T = 1 + (exterior L¹ mass)/(slit-parameter interval length)
gives the logarithmic loss with additive constant ≤1 after division by the length. -/
theorem slit_log_average {m : ℝ} (hm : 0 ≤ m) (a b : ℝ) (U : ℝ → ℝ)
    (hu : Measurable U) (hpos : ∀ x, 0 ≤ U x) (T : ℝ) (hT : 1 ≤ T) :
    (∫⁻ s in Icc a b, ∫⁻ x, ENNReal.ofReal (log (1+U x))*slitDensity m s x) ≤
      ENNReal.ofReal (log T)*volume (Icc a b) +
      ENNReal.ofReal (1/T)*(∫⁻ x, ENNReal.ofReal (U x)) := by
  let L := ENNReal.ofReal (log T)
  let h := ENNReal.ofReal (1/T)
  let u := fun x => ENNReal.ofReal (U x)
  have hU : Measurable u := ENNReal.measurable_ofReal.comp hu
  have B := density_measurable m
  have sliceM (s : ℝ) : Measurable (slitDensity m s) := B.comp (measurable_const.prodMk measurable_id)
  have pT : 0 < T := zero_lt_one.trans_le hT
  have tangent (x : ℝ) : ENNReal.ofReal (log (1+U x)) ≤ L+h*u x := by
    have hx := hpos x
    have harg : 0 < 1+U x := by linarith
    have ht := log_le_sub_one_of_pos (div_pos harg pT)
    rw [log_div harg.ne' pT.ne', add_div] at ht
    have h1 : 1/T ≤ 1 := (div_le_one pT).2 hT
    unfold L h u
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (log_nonneg hT) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [ht,h1,show U x/T=(1/T)*U x by ring]
  let I := Icc a b
  let P (s : ℝ) := ∫⁻ x, u x * slitDensity m s x
  have hP : Measurable P := ((hU.comp measurable_snd).mul B).lintegral_prod_right'
  have bound (s : ℝ) : (∫⁻ x, ENNReal.ofReal (log (1+U x))*slitDensity m s x) ≤ L+h*P s := by
    calc
      _ ≤ ∫⁻ x, L*slitDensity m s x + h*(u x*slitDensity m s x) := by
        apply lintegral_mono
        intro x
        simpa [add_mul, mul_assoc] using mul_le_mul_left (tangent x) (slitDensity m s x)
      _ = L*(∫⁻ x, slitDensity m s x) + h*P s := by
        have hL : Measurable (fun x => L*slitDensity m s x) := measurable_const.mul (sliceM s)
        have hX : Measurable (fun x => u x*slitDensity m s x) := hU.mul (sliceM s)
        rw [lintegral_add_left hL, lintegral_const_mul _ (sliceM s), lintegral_const_mul _ hX]
      _ ≤ _ := by simpa using add_le_add_left (mul_le_mul_right (slit_row_bound hm s) L) (h*P s)
  calc
    _ ≤ ∫⁻ s in I, L+h*P s := lintegral_mono bound
    _ = L*volume I + h*(∫⁻ s in I, P s) := by
      rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
        lintegral_const_mul _ hP]
    _ ≤ _ := by
      exact add_le_add_right (mul_le_mul_right (moving_slit_integral hm a b u hU) h) _

end ModularTwelve
