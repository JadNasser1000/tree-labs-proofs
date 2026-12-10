module
public import Spriet.Kernels
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace Spriet
variable {I : Type*} [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]

/-- Square-summable coordinates are square-integrable for counting measure. -/
theorem countSequence_memLp (a : lp (fun _ : I => ℂ) 2) :
    MemLp (fun i => a i) 2 (Measure.count : Measure I) := by
  apply (memLp_two_iff_integrable_sq_norm (Measurable.of_discrete.aestronglyMeasurable)).mpr
  apply integrable_count_iff.mpr
  simpa using (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) a).summable

def countSequence (a : lp (fun _ : I => ℂ) 2) : Lp ℂ 2 (Measure.count : Measure I) :=
  (countSequence_memLp a).toLp _

theorem countSequence_apply (a : lp (fun _ : I => ℂ) 2) (i : I) : countSequence a i = a i :=
  Measure.ae_count_iff.mp ((countSequence_memLp a).coeFn_toLp) i

/-- The sequence model identifies isometrically, coordinate for coordinate, with counting L². -/
def countSequenceEquiv : lp (fun _ : I => ℂ) 2 ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.count : Measure I) := by
  let L : lp (fun _ : I => ℂ) 2 →ₗᵢ[ℂ] Lp ℂ 2 (Measure.count : Measure I) :=
    { toFun := countSequence
      map_add' a b := by
        apply Lp.ext
        filter_upwards [Lp.coeFn_add (countSequence a) (countSequence b)] with i hi
        rw [hi]
        change countSequence (a + b) i = countSequence a i + countSequence b i
        simp [countSequence_apply]
      map_smul' c a := by
        apply Lp.ext
        filter_upwards [Lp.coeFn_smul c (countSequence a)] with i hi
        simp [hi, countSequence_apply]
      norm_map' a := by
        change ‖countSequence a‖ = ‖a‖
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [l2_norm_sq_integral]
        have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (countSequence a))).mp
          (Lp.memLp (countSequence a))
        rw [integral_countable hi]
        simp only [count_real_singleton, one_smul, countSequence_apply]
        simpa using (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) a).tsum_eq }
  apply LinearIsometryEquiv.ofSurjective L
  intro f
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have h : Memℓp (fun i => f i) 2 := memℓp_gen (by simpa using integrable_count_iff.mp hi)
  refine ⟨⟨fun i => f i, h⟩, Lp.ext (Measure.ae_count_iff.mpr fun i => ?_)⟩
  exact countSequence_apply _ i

theorem countSequenceEquiv_apply (a : lp (fun _ : I => ℂ) 2) (i : I) :
    countSequenceEquiv a i = a i := countSequence_apply a i

end Spriet
