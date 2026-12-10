module
public import Spriet.HaarRescaling
public import Spriet.ProfinitePlancherel

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal ComplexConjugate
namespace Spriet
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (m : Measure G) [m.IsHaarMeasure] [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]

/-- The dual measure of a compact group with Haar mass M is counting measure divided by M. -/
def compactDualMeasure : Measure (G →ₜ* Circle) := (m univ)⁻¹ • Measure.count

omit [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [BorelSpace G] in
theorem compactDualMeasure_haar : (compactDualMeasure m).IsHaarMeasure := by
  let : (Measure.count : Measure (G →ₜ* Circle)).IsHaarMeasure := compact_dual_count_haar
  exact Measure.IsHaarMeasure.smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top m univ))
    (ENNReal.inv_ne_top.mpr (NeZero.ne (m univ)))

/-- Fourier transform for any compact input Haar normalization provided points are separated. -/
def compactFourier (sep : ∀ x y : G, x ≠ y → ∃ χ : G →ₜ* Circle, χ x ≠ χ y) :
    Lp ℂ 2 m ≃ₗᵢ[ℂ] Lp ℂ 2 (compactDualMeasure m) := by
  let c := (m univ)⁻¹
  have hc : c ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top m univ)
  have hf : c ≠ ∞ := ENNReal.inv_ne_top.mpr (NeZero.ne (m univ))
  let : (c • m).IsHaarMeasure := Measure.IsHaarMeasure.smul m hc hf
  exact moveFourierWeight m c hc hf Measure.count (compactPlancherel (c • m) sep)

theorem compactFourier_integral (sep : ∀ x y : G, x ≠ y → ∃ χ : G →ₜ* Circle, χ x ≠ χ y)
    (f : Lp ℂ 2 m) (χ : G →ₜ* Circle) :
    compactFourier m sep f χ = ∫ x, f x * conj (χ x : ℂ) ∂m := by
  let c := (m univ)⁻¹
  have hc : c ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top m univ)
  have hf : c ≠ ∞ := ENNReal.inv_ne_top.mpr (NeZero.ne (m univ))
  let : (c • m).IsHaarMeasure := Measure.IsHaarMeasure.smul m hc hf
  let F := compactPlancherel (c • m) sep
  have he := Measure.ae_count_iff.mp (moveFourierWeight_ae m c hc hf Measure.count F f) χ
  change compactFourier m sep f χ = _ at he
  rw [he]
  change ((c.toReal⁻¹ : ℝ) : ℂ) * F (reweightL2 m c hc hf f) χ = _
  rw [show F (reweightL2 m c hc hf f) χ = _ from compactPlancherel_integral _ sep _ χ,
    integral_smul_measure]
  rw [show (∫ x, reweightL2 m c hc hf f x * conj (χ x : ℂ) ∂m) =
      ∫ x, f x * conj (χ x : ℂ) ∂m from integral_congr_ae
      ((reweightL2_ae m c hc hf f).mono fun x hx => congrArg (· * conj (χ x : ℂ)) hx)]
  have hn : (c.toReal : ℂ) ≠ 0 := by exact_mod_cast (ENNReal.toReal_pos hc hf).ne'
  simp [Complex.real_smul, hn]

/-- On every second-countable profinite abelian group, for every Haar measure, the concrete
dual Haar measure and actual unitary satisfy the Fourier integral on every L² input. -/
theorem profinite_fourier_plancherel [TotallyDisconnectedSpace G] :
    (compactDualMeasure m).IsHaarMeasure ∧
      ∃ F : Lp ℂ 2 m ≃ₗᵢ[ℂ] Lp ℂ 2 (compactDualMeasure m),
        ∀ (f : Lp ℂ 2 m) (χ : G →ₜ* Circle), F f χ = ∫ x, f x * conj (χ x : ℂ) ∂m :=
  ⟨compactDualMeasure_haar m, compactFourier m profinite_characters_separate,
    compactFourier_integral m profinite_characters_separate⟩
end Spriet
