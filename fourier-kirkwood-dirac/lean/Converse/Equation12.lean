module
public import Converse.AllPrimes
public import Compact12.SourceStatement
@[expose] public section

noncomputable section
open MeasureTheory Set InnerProductSpace
open scoped Classical
namespace Spriet.Compact12
attribute [local instance 5] borel canonicalBorel
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
variable (m : Measure G) [m.IsHaarMeasure]

/-- The sharp equivalence, using the exact same ambient states and trace-norm
topology as the staged Eq. (12). Its reverse implication is the staged theorem. -/
theorem equation12_iff_compact_open_chain :
    positiveStates m (positionBasis m) = closure (convexHull ℝ (pureStates m (positionBasis m))) ↔
      ∀ H K : Subgroup G, IsCompact (H : Set G) → IsOpen (H : Set G) →
        IsCompact (K : Set G) → IsOpen (K : Set G) → H ≤ K ∨ K ≤ H := by
  refine ⟨?_,equation12 m⟩
  intro he H K hc ho kc ko
  by_contra! incomparable
  obtain ⟨T,hp,hn⟩ := incomparable_obstructs_equation12 m (positionBasis m) H K hc ho kc ko incomparable.1 incomparable.2
  exact hn (he ▸ hp)

/-- The same equivalence expanded into Fourier KD positivity, trace, and rank
one, so the two sides can be compared directly with Spriet's source. -/
theorem equation12_explicit_iff :
    let b := positionBasis m
    let pos := fun A : TraceOperator (Lp ℂ 2 m) => ∀ᵐ z ∂m.prod (sprietDualHaar m),
      0 ≤ (sprietKD m b (hsRep b A) z).re ∧ (sprietKD m b (hsRep b A) z).im = 0
    ({A : TraceOperator (Lp ℂ 2 m) | (op A).IsPositive ∧
       HasSum (fun k => (inner ℂ (b k) (op A (b k))).re) 1 ∧ pos A} =
      closure (convexHull ℝ {A : TraceOperator (Lp ℂ 2 m) |
        ∃ v : Lp ℂ 2 m, ‖v‖ = 1 ∧ op A = rankOne ℂ v v ∧ pos A})) ↔
    ∀ H K : Subgroup G, IsCompact (H : Set G) → IsOpen (H : Set G) →
        IsCompact (K : Set G) → IsOpen (K : Set G) → H ≤ K ∨ K ≤ H := by
  intro b pos
  have hs : {A : TraceOperator (Lp ℂ 2 m) | (op A).IsPositive ∧
      HasSum (fun k => (inner ℂ (b k) (op A (b k))).re) 1 ∧ pos A} = positiveStates m b :=
    Set.ext fun _ => and_assoc.symm
  have hp : pureStates m b =
      {A : TraceOperator (Lp ℂ 2 m) | ∃ v : Lp ℂ 2 m, ‖v‖ = 1 ∧ op A = rankOne ℂ v v ∧ pos A} :=
    Set.ext (pureStates_iff_bounded m)
  rw [hs,← hp]
  exact equation12_iff_compact_open_chain m
end Spriet.Compact12
