module
public import Converse.PrimeReduction
public import Converse.KleinSection
@[expose] public section

noncomputable section
open MeasureTheory Set InnerProductSpace
open scoped Classical Topology
namespace Spriet.Compact12
open Eq12
open Converse.Klein

/-- Eq. (12) fails for every group admitting a compact-open Klein-four section. -/
theorem klein_section_obstructs_equation12
    {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
    (m : Measure G) [m.IsHaarMeasure]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 m))
    (U V : Subgroup G) (uc : IsCompact (U : Set G)) (uo : IsOpen (U : Set G))
    (vc : IsCompact (V : Set G)) (vo : IsOpen (V : Set G))
    (hUV : U ≤ V) (e : Block U V ≃* Bits) :
    ∃ T ∈ positiveStates m b, T ∉ closure (convexHull ℝ (pureStates m b)) := by
  let : Fintype (Block U V) := Fintype.ofEquiv _ e.symm.toEquiv
  obtain ⟨B,hB,L,hgap,hcone⟩ := klein_block_certificate e
  exact block_witness_obstructs_equation12 m U V uc uo vc vo b hUV B hB L hgap hcone

end Spriet.Compact12
