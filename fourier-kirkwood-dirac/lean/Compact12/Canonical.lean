module
public import Compact12.Equation12
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical Topology
namespace Spriet.Compact12

theorem basis_independent_schatten {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Countable I] [Countable J] (b : HilbertBasis I ℂ E) (c : HilbertBasis J ℂ E) (T : E →L[ℂ] E) :
    (traceClass b T ↔ traceClass c T) ∧ (traceClass b T → schattenOne b T = schattenOne c T) := by
  have h := (traceClass_iff_nuclear b T).trans (traceClass_iff_nuclear c T).symm
  exact ⟨h,fun ht => (nuclearNorm_eq_schattenOne b T ht).symm.trans (nuclearNorm_eq_schattenOne c T (h.mp ht))⟩

theorem trace_distance_formula {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Countable I] (b : HilbertBasis I ℂ E) (S T : TraceOperator E) :
    dist S T = ∑' k, (inner ℂ (b k) (CFC.sqrt ((op S-op T).adjoint.comp (op S-op T)) (b k))).re := by
  rw [dist_eq_norm,norm_traceOperator_schatten b,map_sub]
  rfl

attribute [local instance 5] borel
theorem canonicalBorel (X : Type*) [TopologicalSpace X] : @BorelSpace X _ (borel X) := ⟨rfl⟩
attribute [local instance 5] canonicalBorel

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
variable (m : Measure G) [m.IsHaarMeasure]

def positionIndex : Set (Lp ℂ 2 m) := (exists_countable_l2_basis (ν := m)).choose
instance positionIndex_countable : Countable (positionIndex m) := (exists_countable_l2_basis (ν := m)).choose_spec.1
def positionBasis : HilbertBasis (positionIndex m) ℂ (Lp ℂ 2 m) := (exists_countable_l2_basis (ν := m)).choose_spec.2.some

theorem pureStates_iff_bounded (T : TraceOperator (Lp ℂ 2 m)) :
    T ∈ pureStates m (positionBasis m) ↔ ∃ v : Lp ℂ 2 m, ‖v‖ = 1 ∧
      op T = InnerProductSpace.rankOne ℂ v v ∧ sourceKDPositive m (positionBasis m) (hsRep (positionBasis m) T) := by
  let b := positionBasis m
  constructor
  · rintro ⟨v,hv,he,hq⟩
    refine ⟨v,hv,(underlying_hsRep b T).symm.trans ((congrArg (hsUnderlying b) he).trans (kernelOperator_rankOne v v)),?_⟩
    filter_upwards [hq] with z hz
    obtain ⟨r,hr,eq⟩ := hz
    change 0 ≤ (sprietKD m b (hsRep b T) z).re ∧ (sprietKD m b (hsRep b T) z).im = 0
    rw [eq]
    exact ⟨hr,rfl⟩
  · rintro ⟨v,hv,he,hq⟩
    refine ⟨v,hv,(hsRep_unique b ((kernelOperator_rankOne v v).trans he.symm)).symm,?_⟩
    filter_upwards [hq] with z hz
    exact ⟨_,hz.1,Complex.ext rfl hz.2⟩

/-- Original sufficiency statement with canonical Borel structures and an internally chosen
position basis. The sole restriction beyond the ambient second-countable Hausdorff LCA group
and choice of Haar measure is total ordering of compact open subgroups. -/
theorem equation12 (chain : ∀ H K : Subgroup G, IsCompact (H : Set G) → IsOpen (H : Set G) →
      IsCompact (K : Set G) → IsOpen (K : Set G) → H ≤ K ∨ K ≤ H) :
    positiveStates m (positionBasis m) = closure (convexHull ℝ (pureStates m (positionBasis m))) :=
  equation12_sufficient m (positionBasis m) chain

end Spriet.Compact12
