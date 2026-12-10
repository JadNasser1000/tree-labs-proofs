import CollarOverlap
noncomputable section
namespace Treelabs.CollarTransport
open Treelabs.AnalyticGerms Treelabs.Directions Treelabs.Curvature Treelabs.SeedCharts Treelabs.CollarFields
open Treelabs.CollarProgram Treelabs.CollarOverlap Treelabs.InversionGerm Treelabs.GermPullback
open Treelabs.TransitionDerivative Treelabs.BackgroundOverlap
open scoped BigOperators
set_option maxHeartbeats 1200000
def opsFor (u : Slot → A) : Ops A := ⟨u,number,da⟩
theorem equals_evaluation (n : Bool) (y : I → ℝ) (u : Slot → A) (i : Slot) :
    System.rhs (opsFor u) (CollarBackground.bg n y) i=evaluate u (rhs (prescribed n y) i) := by
  cases i <;> simp only [System.rhs,System.lapHat,System.divW,System.divT,
    System.gamma,System.mixedT,System.mixedA,System.wNorm,System.pairTrace,System.baseT,System.raised,
    System.sum2,System.half,System.delta,sub_eq_add_neg] <;> rfl
def Equation (n : Bool) (y : I → ℝ) (u : Slot → A) (i : Slot) :=
  dr (u i)=System.rhs (opsFor u) (CollarBackground.bg n y) i
theorem scalar_transport (n : Bool) (y : I → ℝ) (hu : t (embed y)≠0) :
    let v := candidate n y hu
    Equation n y v .u ∧ Equation n y v .z ∧ Equation n y v .v ∧
    Equation n y v .e ∧ Equation n y v .b ∧ ∀ i, Equation n y v (.p i) := by
  let m := (transition y hu).pull
  let u := U (!n) (opposite y)
  let h := CollarBackground.bg (!n) (opposite y)
  let v := candidate n y hu
  have md (i : Slot) : dr (m (u i))=m (System.rhs (opsFor u) h i) :=
    (transverse y hu (u i)).2.trans (congrArg m (collar_equations (!n) (opposite y) i))
  have halfMap : m (number (1/2))=number (1/2) := by
    rw [number_eq]; rfl
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change dr (m (u .u))=number (1/2)*m (u .h)
    exact (md .u).trans ((map_mul m _ _).trans (congrArg (·*m (u .h)) halfMap))
  · exact (md .z).trans (map_mul m _ _)
  · exact (md .v).trans (by change m (-(u .h*u .v))= -(m (u .h)*m (u .v)); rw [map_neg,map_mul])
  · exact (md .e).trans (by change m (-(u .h*u .e))= -(m (u .h)*m (u .e)); rw [map_neg,map_mul])
  · exact (md .b).trans (by change m (-(u .h*u .b))= -(m (u .h)*m (u .b)); rw [map_neg,map_mul])
  · intro i
    change d (sp 0) (∑ k,J y hu k i*m (u (.p k)))=number (1/2)*da i (m (u .h))
    have p (k : I) : d (sp 0) (m (u (.p k)))=number (1/2)*m (da k (u .h)) :=
      (md (.p k)).trans ((map_mul m _ _).trans (congrArg (·*m (da k (u .h))) halfMap))
    have j (k : I) : d (sp 0) (J y hu k i)=0 := jac_radial y hu k i
    rw [show da i (m (u .h))=_ from angular_chain y hu (u .h) i]
    simp only [Fin.sum_univ_two,d_add,d_mul,j,p,zero_mul,zero_add]; change _=number (1/2)*(J y hu 0 i*m (da 0 (u .h))+J y hu 1 i*m (da 1 (u .h))); ring

/-- Exact reduction for the transformed collar solution. The scalar,
gradient and both Maxwell transport equations and the initial agreement
are already discharged. -/
theorem collar_agreement_iff (n : Bool) (y : I → ℝ) (hu : t (embed y)≠0) :
    let v := candidate n y hu
    v=U n y ↔ Equation n y v .h ∧ Equation n y v .tau ∧ ∀ i, Equation n y v (.w i) := by
  dsimp only
  constructor
  · intro h; rw [h]; exact ⟨collar_equations ..,collar_equations ..,fun _ => collar_equations ..⟩
  intro hh
  have hs := scalar_transport n y hu
  apply ChartUniqueness.collar_unique _ _ _ (initial_overlap n y hu)
  intro i; rw [← equals_evaluation]
  change Equation n y _ i
  cases i with
  | u => exact hs.1
  | z => exact hs.2.1
  | v => exact hs.2.2.1
  | e => exact hs.2.2.2.1
  | b => exact hs.2.2.2.2.1
  | p i => exact hs.2.2.2.2.2 i
  | h => exact hh.1
  | tau => exact hh.2.1
  | w i => exact hh.2.2 i
end Treelabs.CollarTransport
