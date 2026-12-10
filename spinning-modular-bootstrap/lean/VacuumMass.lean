import VacuumCrossing

namespace ModularTwelve
open Real MeasureTheory Set

noncomputable def signedCardy (α : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  f p*(vacuumChiral α p.1*vacuumChiral α p.2)

/-- Strict vacuum positivity forces a genuine strict mass imbalance for the original
functional on the quadrant, before taking its mixed finite difference. -/
theorem vacuum_disk_imbalance {α ε r : ℝ} (hα : 2≤α) (hε : 0<ε)
    {f : ℝ × ℝ → ℝ} (hf : Measurable f) (hs : ∀ p,f p.swap=f p)
    (hi : Integrable (fun p => |f p| * exp ((4*π*α+ε)*(p.1+p.2))) quadrantVolume)
    (hv : 0<(vacuumEvaluation α f).re) (houtside : ∀ p, ¬inDisk r p → 0≤f p) :
    let w := signedCardy α f
    let D := {p | inDisk r p}
    let J := ∫ p in D, |w p| ∂quadrantVolume
    Integrable w quadrantVolume ∧ 0<J ∧ (∫ p in Dᶜ, |w p| ∂quadrantVolume)<J := by
  let w := signedCardy α f
  let D := {p | inDisk r p}
  have md : MeasurableSet D := measurableSet_le (measurable_fst.pow_const 2 |>.add (measurable_snd.pow_const 2)) measurable_const
  rw [fourier_vacuum_crossing hα hε hf hs hi,Complex.ofReal_re] at hv
  have coeff : 0<2*(4*π*α)/π := by have hp : 0<α := lt_of_lt_of_le (by norm_num) hα; positivity
  have neg : (∫ p,w p ∂quadrantVolume)<0 := by
    change 0 < -(2*(4*π*α)/π)*(∫ p,w p ∂quadrantVolume) at hv
    by_contra! h
    linarith only [hv,mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr coeff.le) h]
  have iw : Integrable w quadrantVolume := by
    by_contra h
    rw [integral_undef h] at neg
    exact lt_irrefl _ neg
  have E : (∫ p in Dᶜ, |w p| ∂quadrantVolume) = ∫ p in Dᶜ,w p ∂quadrantVolume := by
    apply setIntegral_congr_fun md.compl
    intro p hp
    exact abs_of_nonneg (mul_nonneg (houtside p hp)
      (mul_nonneg (physical_chiral_nonneg hα _) (physical_chiral_nonneg hα _)))
  have L := integral_mono_ae (μ:=quadrantVolume.restrict D) iw.abs.integrableOn.neg iw.integrableOn
    (ae_of_all _ (fun p => neg_abs_le (w p)))
  change (∫ p in D,-|w p| ∂quadrantVolume) ≤ _ at L
  rw [integral_neg] at L
  have total := integral_add_compl md iw
  have gap : (∫ p in Dᶜ,|w p| ∂quadrantVolume) < ∫ p in D,|w p| ∂quadrantVolume := by
    rw [E]; linarith only [total,neg,L]
  exact ⟨iw,(integral_nonneg (fun p => abs_nonneg (w p))).trans_lt gap,gap⟩

end ModularTwelve
