module
public import Spriet.CompactOpenFourier
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Spriet

/-- A measure-free adapter for continuous character separation, with regular Haar
chosen inside the proof. It can be used before constructing dual Haar measure. -/
theorem lca_character_separation {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] (x y : G) (h : x ≠ y) :
    ∃ χ : G →ₜ* Circle, χ x ≠ χ y := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  obtain ⟨K⟩ : Nonempty (TopologicalSpace.PositiveCompacts G) := inferInstance
  exact spectral_characters_separate (Measure.haarMeasure K) x y h

/-- Compact-open subgroups have separating continuous characters. This form
accepts a subgroup and its compactness and is independent of a Fourier realization. -/
theorem compactOpen_character_separation {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (U : Subgroup G) (hc : IsCompact (U : Set G))
    (x y : U) (h : x ≠ y) : ∃ χ : U →ₜ* Circle, χ x ≠ χ y := by
  let : CompactSpace U := isCompact_iff_compactSpace.mp hc
  exact lca_character_separation x y h
end Spriet
