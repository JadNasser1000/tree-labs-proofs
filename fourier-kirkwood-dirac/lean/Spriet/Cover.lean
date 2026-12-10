module

public import Spriet.Rectangles
public import Mathlib.Topology.Bases

@[expose] public section

open Set Filter MeasureTheory TopologicalSpace

namespace Spriet

/-- All compact open subsets of a second-countable space form a countable family. -/
theorem countable_compact_opens (X : Type*) [TopologicalSpace X] [SecondCountableTopology X] :
    {U : Set X | IsCompact U ∧ IsOpen U}.Countable := by
  classical
  obtain ⟨B, hb⟩ := exists_seq_basis X
  let unionBasis := fun t : Finset ℕ => ⋃ i ∈ t, B i
  apply (Set.countable_range unionBasis).mono
  rintro U ⟨hc, ho⟩
  let I := {i : ℕ // B i ⊆ U}
  have cover : U ⊆ ⋃ i : I, B i := by
    intro x hx
    obtain ⟨_, ⟨i, rfl⟩, hxi, hsub⟩ := hb.isOpen_iff.mp ho x hx
    exact mem_iUnion.mpr ⟨⟨i, hsub⟩, hxi⟩
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover (fun i : I => B i)
    (fun i => hb.isOpen (mem_range_self _)) cover
  refine ⟨t.image Subtype.val, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact j.2 hxi
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion₂.mpr ⟨i.val, Finset.mem_image_of_mem _ hi, hxi⟩

/-- The concrete character-incidence rectangles cover almost every incidence on a compact group.
Frequency measure is arbitrary and s-finite. -/
theorem ae_incidence_rectangle_compact {G : Type*} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
    (μ : Measure G) [μ.IsHaarMeasure]
    (ν : Measure (G →ₜ* Circle)) [SFinite ν] :
    ∀ᵐ z ∂μ.prod ν, z.2 z.1 = 1 →
      ∃ U : Subgroup G, IsCompact (U : Set G) ∧ IsOpen (U : Set G) ∧ z.1 ∈ U ∧
        ∀ u ∈ U, z.2 u = 1 := by
  filter_upwards [ae_incidence_rectangle_on_compact_opens μ ν] with z hz h
  exact hz h ⟨⊤, isCompact_univ, isOpen_univ, Subgroup.mem_top _⟩

/-- The global cover, with the exact residual Pontryagin null-fiber input displayed.
Horizontal null fibers and the pointwise rectangle construction are derived. -/
theorem ae_incidence_rectangle_of_vertical_null {G : Type*} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
    (μ : Measure G) [μ.IsHaarMeasure]
    (ν : Measure (G →ₜ* Circle)) [SFinite ν]
    (hv : ∀ g : G, 0 < ν {χ | χ g = 1} →
      ∃ V : Subgroup G, IsCompact (V : Set G) ∧ IsOpen (V : Set G) ∧ g ∈ V) :
    ∀ᵐ z ∂μ.prod ν, z.2 z.1 = 1 →
      ∃ U : Subgroup G, IsCompact (U : Set G) ∧ IsOpen (U : Set G) ∧ z.1 ∈ U ∧
        ∀ u ∈ U, z.2 u = 1 := by
  let s : Set ((G →ₜ* Circle) × G) := {z | z.1 z.2 = 1}
  have hev : Continuous (fun z : (G →ₜ* Circle) × G => z.1 z.2) := continuous_eval
  have hs : MeasurableSet s := (isClosed_eq hev continuous_const).measurableSet
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := ν)).quasiMeasurePreserving
    |>.ae (ae_positive_horizontal_fiber ν μ hs)
  filter_upwards [ae_incidence_rectangle_on_compact_opens μ ν, hswap] with z hH hV h
  exact hH h (hv z.1 (hV h))

end Spriet
