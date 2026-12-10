module
public import Spriet.IncidenceSynthesis
public import Pontryagin.SeparationBound
@[expose] public section
noncomputable section
open MeasureTheory Set Submodule
open scoped ComplexConjugate
namespace Spriet
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable (m : Measure G) [m.IsHaarMeasure]
variable (K : OpenWindows G)

include m in
omit [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)] in
theorem compactOpen_separation (x y : K.1) (h : x ≠ y) :
    ∃ χ : K.1 →ₜ* Circle, χ x ≠ χ y := by
  obtain ⟨χ,hχ⟩ := spectral_characters_separate m (x : G) (y : G) (fun e => h (Subtype.ext e))
  let r : K.1 →ₜ* Circle := { toMonoidHom := χ.toMonoidHom.comp K.1.subtype,
                               continuous_toFun := χ.continuous.comp continuous_subtype_val }
  exact ⟨r,hχ⟩

/-- Fourier–Plancherel for every second-countable LCA group with a compact-open subgroup. -/
def compactOpenPlancherel : Lp ℂ 2 m ≃ₗᵢ[ℂ] Lp ℂ 2 (windowDualMeasure m K.1 K.2.1 K.2.2) :=
  windowPlancherel m K.1 K.2.1 K.2.2 (compactOpen_separation m K)

theorem compactOpenPlancherel_integral (f : Lp ℂ 2 m) (hf : Integrable (fun t => f t) m) :
    compactOpenPlancherel m K f =ᵐ[windowDualMeasure m K.1 K.2.1 K.2.2] groupFourierIntegral m f :=
  windowPlancherel_integrable m K.1 K.2.1 K.2.2 (compactOpen_separation m K) f hf

variable {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 m))

def compactOpenKD : HSOperators m b ≃ₗᵢ[ℂ] Lp ℂ 2 (m.prod (windowDualMeasure m K.1 K.2.1 K.2.2)) :=
  windowOperatorKD m K.1 K.2.1 K.2.2 (compactOpen_separation m K) b

def compactOpenCharacteristic : HSOperators m b ≃ₗᵢ[ℂ] Lp ℂ 2 (m.prod (windowDualMeasure m K.1 K.2.1 K.2.2)) :=
  windowCharacteristic m b K (compactOpen_separation m K)

/-- Incidence support and Hermitian reversal imply actual real operator synthesis on
every compact-open group, without an additional Fourier or separation hypothesis. -/
theorem compactOpen_incidence_synthesis (A : HSOperators m b) :
    let X := compactOpenCharacteristic m K b
    let p := m.prod (windowDualMeasure m K.1 K.2.1 K.2.2)
    (∀ᵐ z ∂p, z.2 z.1 ≠ 1 → X A z = 0) →
    (∀ᵐ z ∂p, X A z⁻¹ = conj (X A z)) →
    A ∈ (span ℝ (range (haarProjectorFamily m b))).topologicalClosure := by
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  let : SecondCountableTopology (G →ₜ* Circle) := (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  let : (windowDualMeasure m K.1 K.2.1 K.2.2).IsHaarMeasure := windowDualMeasure_haar m K.1 K.2.1 K.2.2
  exact incidence_haar_real_synthesis m b _ (compactOpenPlancherel m K) K (spectral_characters_separate m)
    (compactOpenPlancherel_integral m K) A
end Spriet
