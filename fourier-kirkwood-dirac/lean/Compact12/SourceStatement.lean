module
public import Compact12.Canonical
@[expose] public section
noncomputable section
open MeasureTheory Set InnerProductSpace
open scoped Classical Topology
namespace Spriet.Compact12

theorem density_change_basis {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Countable I] (b : HilbertBasis I ℂ E) (c : HilbertBasis J ℂ E) : densityStates b ⊆ densityStates c := by
  intro T h
  obtain ⟨u,he,hs⟩ := Global.positive_expansion b (op T) h.1 h.2
  exact ⟨h.1,he.tsum_eq ▸ Global.trace_series u he.summable (op T) hs c⟩

theorem density_basis_independent {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Countable I] [Countable J] (b : HilbertBasis I ℂ E) (c : HilbertBasis J ℂ E) :
    densityStates b = densityStates c :=
  Set.Subset.antisymm (density_change_basis b c) (density_change_basis c b)

attribute [local instance 5] borel canonicalBorel
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
variable (m : Measure G) [m.IsHaarMeasure]

/-- Expanded source statement. The ambient space is the full trace ideal; its distance
is the positive-basis trace of the modulus of the operator difference. Both KD tests
use the concrete whole-group Fourier transform and its paired Haar measure. -/
theorem equation12_explicit (chain : ∀ H K : Subgroup G, IsCompact (H : Set G) → IsOpen (H : Set G) →
      IsCompact (K : Set G) → IsOpen (K : Set G) → H ≤ K ∨ K ≤ H) :
    let b := positionBasis m
    let pos := fun A : TraceOperator (Lp ℂ 2 m) => ∀ᵐ z ∂m.prod (sprietDualHaar m),
      0 ≤ (sprietKD m b (hsRep b A) z).re ∧ (sprietKD m b (hsRep b A) z).im = 0
    {A : TraceOperator (Lp ℂ 2 m) | (op A).IsPositive ∧
       HasSum (fun k => (inner ℂ (b k) (op A (b k))).re) 1 ∧ pos A} =
      closure (convexHull ℝ {A : TraceOperator (Lp ℂ 2 m) |
        ∃ v : Lp ℂ 2 m, ‖v‖ = 1 ∧ op A = rankOne ℂ v v ∧ pos A}) := by
  intro b pos
  have hs : {A : TraceOperator (Lp ℂ 2 m) | (op A).IsPositive ∧
      HasSum (fun k => (inner ℂ (b k) (op A (b k))).re) 1 ∧ pos A} = positiveStates m b :=
    Set.ext fun _ => and_assoc.symm
  have hp : pureStates m b =
      {A : TraceOperator (Lp ℂ 2 m) | ∃ v : Lp ℂ 2 m, ‖v‖ = 1 ∧ op A = rankOne ℂ v v ∧ pos A} :=
    Set.ext (pureStates_iff_bounded m)
  rw [hs,← hp]
  exact equation12 m chain
end Spriet.Compact12
