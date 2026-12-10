module
public import Eq12.LiftSymbol

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Spriet.Eq12
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable (m : Measure G) [m.IsHaarMeasure] (U V : Subgroup G)
  (uc : IsCompact (U : Set G)) (uo : IsOpen (U : Set G))
  (vc : IsCompact (V : Set G)) (vo : IsOpen (V : Set G))
  (sep : ∀ x y : V, x ≠ y → ∃ χ : V →ₜ* Circle, χ x ≠ χ y)
variable {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 m))
variable [Fintype (Block U V)]

/-- All positive finite operators lift through the actual block isometry.
The summands in a positive decomposition need no KD sign assumption. -/
theorem lifted_mixed_symbol (hUV : U ≤ V) (B : FinOp (Block U V)) (hB : B.IsPositive) :
    let J := (lift m U V uc uo hUV).toContinuousLinearMap
    ∃ A : HSOperators m b, hsUnderlying b A = J.comp (B.comp J.adjoint) ∧
      windowOperatorKD m V vc vo sep b A =ᵐ[m.prod (windowDualMeasure m V vc vo)] fun z =>
        if hx : z.1 ∈ V then if hχ : z.2 ∈ dualWindow U then
          (Fintype.card (Block U V) : ℂ) * finiteKD B
            (QuotientGroup.mk (⟨z.1,hx⟩ : V)) (restrictFrequency U V z.2 hχ)
          else 0 else 0 := by
  intro J
  obtain ⟨n,u,hu⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp hB
  let A (i : Fin n) := kernelToHS b (rankKernel (J (u i)) (J (u i)))
  refine ⟨∑ i, A i, ?_, ?_⟩
  · rw [map_sum,hu]
    have hA (i : Fin n) : hsUnderlying b (A i) = InnerProductSpace.rankOne ℂ (J (u i)) (J (u i)) :=
      kernelOperator_rankOne _ _
    apply ContinuousLinearMap.ext
    intro x
    simp only [_root_.sum_apply,hA,ContinuousLinearMap.comp_apply,InnerProductSpace.rankOne_apply,
      map_sum,map_smul,ContinuousLinearMap.adjoint_inner_right]
  · let D := windowOperatorKD m V vc vo sep b
    change D (∑ i, A i) =ᵐ[_] _
    rw [map_sum]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => D (A i)),
      ae_all_iff.mpr (fun i => lifted_rank_symbol m U V uc uo vc vo sep b hUV (u i) (u i))] with z hz he
    rw [hz,Finset.sum_apply]
    change (∑ i, D (A i) z) = _
    change ∀ i, D (A i) z = _ at he
    simp_rw [he]
    split
    · split
      · rw [hu]
        simp only [finiteKD,_root_.sum_apply,inner_sum,Finset.mul_sum]
      · simp
    · simp

end Spriet.Eq12
