module
public import Converse.PrimeReduction
@[expose] public section

noncomputable section
open MeasureTheory InnerProductSpace Set
open scoped Classical
namespace Spriet.Compact12
open Eq12
variable {F D : Type*} [CommGroup F] [Fintype F] [DecidableEq F] [CommGroup D] [Fintype D] [DecidableEq D]

private abbrev U (e : F ≃* D) := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.toEquiv

private theorem reindex_kd (e : F ≃* D) (B : FinOp F) (x : F) (γ : D →* Circle) :
    finiteKD (pushOp (U e : EuclideanSpace ℂ F →L[ℂ] _) B) (e x) γ = finiteKD B x (γ.comp e.toMonoidHom) := by
  have four : fourierVector γ = U e (fourierVector (γ.comp e.toMonoidHom)) := by
    ext j
    obtain ⟨i,rfl⟩ := e.surjective j
    change (((Real.sqrt (Fintype.card D : ℝ))⁻¹ : ℝ) : ℂ) * (γ (e i) : ℂ) =
      (((Real.sqrt (Fintype.card F : ℝ))⁻¹ : ℝ) : ℂ) * (γ (e (e.symm (e i))) : ℂ)
    rw [e.symm_apply_apply,Fintype.card_congr e.toEquiv]
  have delta : EuclideanSpace.single (e x) (1 : ℂ) = U e (EuclideanSpace.single x 1) :=
    (EuclideanSpace.piLpCongrLeft_single e.toEquiv x 1).symm
  rw [finiteKD,finiteKD,four,delta]
  change inner ℂ (U e _) (U e _) * inner ℂ (U e _) (U e (B (((U e : EuclideanSpace ℂ F →L[ℂ] _).adjoint) (U e _)))) = _
  simp only [LinearIsometryEquiv.inner_map_map,(U e).adjoint_eq_symm]
  congr 3
  exact (U e).symm_apply_apply _

theorem separator_reindex (e : F ≃* D) (s : HasFiniteSeparator F) : HasFiniteSeparator D := by
  obtain ⟨B,⟨pos,tr,kd⟩,L,hgap,hcone⟩ := s
  let J := (U e).toLinearIsometry
  let S := J.toContinuousLinearMap
  let C := (pushOp S.adjoint).restrictScalars ℝ
  have retract : pushOp S.adjoint (pushOp S B) = B := push_retract J B
  refine ⟨pushOp S B,⟨pos.conj_adjoint S,?_,?_⟩,L.comp C,?_,?_⟩
  · change LinearMap.trace ℂ _ (S.comp (B.comp S.adjoint)).toLinearMap = 1
    rw [show S.adjoint = (U e).symm.toContinuousLinearEquiv.toContinuousLinearMap from (U e).adjoint_eq_symm]
    exact (LinearMap.trace_conj' B.toLinearMap (U e).toLinearEquiv).trans tr
  · intro x γ
    obtain ⟨y,rfl⟩ := e.surjective x
    have eqn : finiteKD (pushOp S B) (e y) γ = _ := reindex_kd e B y γ
    rw [eqn]
    exact kd _ _
  · change 0 < L (pushOp S.adjoint (pushOp S B))
    rwa [retract]
  · intro v h
    change L (pushOp S.adjoint (rankOne ℂ v v)) ≤ 0
    rw [push_rank]
    apply hcone
    intro x γ
    let y := S.adjoint v
    let δ := γ.comp e.symm.toMonoidHom
    have back : δ.comp e.toMonoidHom = γ := by ext i; simp [δ]
    have hS : S y = v := by
      change U e ((U e : EuclideanSpace ℂ F →L[ℂ] _).adjoint v) = v
      rw [(U e).adjoint_eq_symm]
      exact (U e).apply_symm_apply v
    have eqn := reindex_kd e (rankOne ℂ y y) x δ
    change finiteKD (pushOp S (rankOne ℂ y y)) (e x) δ = _ at eqn
    rw [push_rank,hS,back] at eqn
    rw [← eqn]
    exact h _ _

/-- Only ordinary certificates for the canonical finite ZMod models are needed. -/
theorem converse_of_canonical_prime_certificates
    (cert : ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime],
      HasFiniteSeparator (Multiplicative (ZMod p × ZMod q)))
    {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
    (m : Measure G) [m.IsHaarMeasure] {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 m))
    (H K : Subgroup G) (hc : IsCompact (H : Set G)) (ho : IsOpen (H : Set G))
    (kc : IsCompact (K : Set G)) (ko : IsOpen (K : Set G)) (hk : ¬ H ≤ K) (kh : ¬ K ≤ H) :
    ∃ T ∈ positiveStates m b, T ∉ closure (convexHull ℝ (pureStates m b)) := by
  apply converse_of_prime_pair_certificates _ m b H K hc ho kc ko hk kh
  intro F _ _ _ p q hp hq e
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  exact separator_reindex e.symm (cert p q)

end Spriet.Compact12
