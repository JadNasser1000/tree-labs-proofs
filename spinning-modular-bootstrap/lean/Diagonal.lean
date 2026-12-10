import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace ModularTwelve
open MeasureTheory Set Filter
open scoped ENNReal Matrix

def diagonalMap (p : ℝ × ℝ) : ℝ × ℝ := (p.1+p.2,p.1-p.2)

theorem diagonal_volume :
    Measure.map diagonalMap volume = (2:ℝ≥0∞)⁻¹ • (volume : Measure (ℝ × ℝ)) := by
  let e : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.finTwoArrow
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]
  let L := Matrix.toLin' M
  have hL : LinearMap.det L = -2 := by
    rw [LinearMap.det_toLin']; norm_num [M, Matrix.det_fin_two]
  have hm := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Fin 2 → ℝ))
    (f:=L) (by rw [hL]; norm_num)
  have he : MeasurePreserving e volume volume := volume_preserving_finTwoArrow ℝ
  have hcomp : diagonalMap ∘ e = e ∘ L := by
    funext x
    change (x 0+x 1, x 0-x 1) = ((M *ᵥ x) 0,(M *ᵥ x) 1)
    simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
  have hdiag : Measurable diagonalMap := by unfold diagonalMap; fun_prop
  have hLm : Measurable L := L.continuous_of_finiteDimensional.measurable
  calc
    _ = Measure.map diagonalMap (Measure.map e volume) := by rw [he.map_eq]
    _ = Measure.map (e ∘ L) volume := by rw [Measure.map_map hdiag e.measurable, hcomp]
    _ = Measure.map e (Measure.map L volume) := (Measure.map_map e.measurable hLm).symm
    _ = _ := by
      rw [hm, Measure.map_smul _ e.measurable.aemeasurable, he.map_eq, hL]
      norm_num
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num

noncomputable def orderedPart (f : ℝ × ℝ → ℝ≥0∞) (z : ℝ × ℝ) :=
  if 0 ≤ z.2 ∧ z.2 ≤ z.1 then f z else 0

noncomputable def quadrantPart (f : ℝ × ℝ → ℝ≥0∞) (z : ℝ × ℝ) :=
  if 0 ≤ z.1 ∧ 0 ≤ z.2 then f z else 0

/-- Constant lost in converting quadrant mass to the good diagonal slices. -/
theorem quadrant_to_slices (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f)
    (hsym : ∀ z, f z.swap = f z) :
    (∫⁻ z, quadrantPart f z) = 4 * ∫⁻ p, orderedPart f (diagonalMap p) := by
  have hT : Measurable (orderedPart f) := Measurable.ite
    ((measurableSet_le measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_fst))
    hf measurable_const
  have hne : ∀ᵐ z : ℝ × ℝ ∂(volume.prod volume), z.1 ≠ z.2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).2
    filter_upwards with x
    simpa only [ne_comm] using (Measure.ae_ne (volume : Measure ℝ) x)
  have hsplit : (∫⁻ z, quadrantPart f z) = ∫⁻ z, orderedPart f z + orderedPart f z.swap := by
    apply lintegral_congr_ae
    filter_upwards [hne] with z hz
    rcases lt_or_gt_of_ne hz with h | h
    · by_cases hp : 0 ≤ z.1
      · simp [quadrantPart, orderedPart, hp, hp.trans h.le, not_le.mpr h, h.le, hsym]
      · simp [quadrantPart, orderedPart, hp, not_le.mpr h]
    · by_cases hp : 0 ≤ z.2
      · simp [quadrantPart, orderedPart, hp, hp.trans h.le, not_le.mpr h, h.le]
      · simp [quadrantPart, orderedPart, hp, not_le.mpr h]
  have hj := lintegral_map (μ := volume) hT (show Measurable diagonalMap by unfold diagonalMap; fun_prop)
  rw [diagonal_volume, lintegral_smul_measure] at hj
  have hswap : (∫⁻ z : ℝ × ℝ, orderedPart f z.swap) = ∫⁻ z, orderedPart f z :=
    lintegral_prod_swap (μ:=volume) (ν:=volume) _
  rw [hsplit, lintegral_add_left hT, hswap, ← hj]
  simp only [smul_eq_mul, ← mul_assoc, ← two_mul]
  rw [show (4:ℝ≥0∞)=2*2 by norm_num, mul_assoc (2:ℝ≥0∞) 2 2⁻¹,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]

end ModularTwelve
