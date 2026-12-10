module
public import Spriet.CompactCharacters
public import Spriet.ProfiniteSeparation
public import Spriet.CountingL2
public import Spriet.KernelFourier
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate ENNReal
namespace Spriet

/-- Counting measure on a discrete topological group is a genuine Haar measure. -/
theorem discrete_count_haar {D : Type*} [Group D] [TopologicalSpace D] [DiscreteTopology D]
    [MeasurableSpace D] [BorelSpace D] : (Measure.count : Measure D).IsHaarMeasure := by
  apply Measure.isHaarMeasure_of_isCompact_nonempty_interior _ ({1} : Set D) isCompact_singleton
  · rw [(isOpen_discrete _).interior_eq]
    exact singleton_nonempty _
  · simp
  · simp

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (m : Measure G) [m.IsHaarMeasure] [IsProbabilityMeasure m]

include m in
theorem countable_compact_dual (sep : ∀ x y : G, x ≠ y → ∃ χ : G →ₜ* Circle, χ x ≠ χ y) :
    Countable (G →ₜ* Circle) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  exact hilbertBasis_index_countable (compactCharBasis m sep)

variable [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]

/-- Compact-group Plancherel under explicit point separation, on the actual counting dual. -/
def compactPlancherel (sep : ∀ x y : G, x ≠ y → ∃ χ : G →ₜ* Circle, χ x ≠ χ y) :
    Lp ℂ 2 m ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.count : Measure (G →ₜ* Circle)) := by
  let : Countable (G →ₜ* Circle) := countable_compact_dual m sep
  exact (compactCharBasis m sep).repr.trans countSequenceEquiv

theorem compactPlancherel_integral (sep : ∀ x y : G, x ≠ y → ∃ χ : G →ₜ* Circle, χ x ≠ χ y)
    (f : Lp ℂ 2 m) (χ : G →ₜ* Circle) :
    compactPlancherel m sep f χ = ∫ x, f x * conj (χ x : ℂ) ∂m := by
  let : Countable (G →ₜ* Circle) := countable_compact_dual m sep
  exact (countSequenceEquiv_apply _ _).trans (compactCharBasis_coeff m sep f χ)

/-- Unconditional Fourier–Plancherel for compact totally disconnected second-countable
abelian groups, normalized by Haar probability on the group and counting on the dual. -/
def profinitePlancherel [TotallyDisconnectedSpace G] :
    Lp ℂ 2 m ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.count : Measure (G →ₜ* Circle)) :=
  compactPlancherel m profinite_characters_separate

theorem profinitePlancherel_integral [TotallyDisconnectedSpace G] (f : Lp ℂ 2 m)
    (χ : G →ₜ* Circle) : profinitePlancherel m f χ = ∫ x, f x * conj (χ x : ℂ) ∂m :=
  compactPlancherel_integral m profinite_characters_separate f χ

omit [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem compact_dual_count_haar :
    (Measure.count : Measure (G →ₜ* Circle)).IsHaarMeasure := by
  let : DiscreteTopology (G →ₜ* Circle) := inferInstanceAs (DiscreteTopology (PontryaginDual G))
  exact discrete_count_haar

end Spriet
