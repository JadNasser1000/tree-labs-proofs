module
public import Eq12.LiftSymbol

@[expose] public section
noncomputable section
open MeasureTheory Set InnerProductSpace
open scoped Classical
namespace Spriet.Eq12
universe u
variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable (m : Measure G) [m.IsHaarMeasure] (U V : Subgroup G)
  (uc : IsCompact (U : Set G)) (uo : IsOpen (U : Set G))
  (vc : IsCompact (V : Set G)) (vo : IsOpen (V : Set G))
  (sep : ∀ x y : V, x ≠ y → ∃ χ : V →ₜ* Circle, χ x ≠ χ y)
variable {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 m)) [Fintype (Block U V)]

/-- The centered ambient corner PAP is a finite nonnegative sum of actual unit,
ambient-KD-positive rank-one operators under the compact-open chain condition. -/
theorem lifted_corner_cone (chain : ∀ H K : Subgroup G, IsCompact (H : Set G) → IsOpen (H : Set G) →
    IsCompact (K : Set G) → IsOpen (K : Set G) → H ≤ K ∨ K ≤ H)
    (hUV : U ≤ V) (A : HSOperators m b) (ha : (hsUnderlying b A).IsPositive)
    (hA : ∀ᵐ z ∂m.prod (windowDualMeasure m V vc vo),
      0 ≤ (windowOperatorKD m V vc vo sep b A z).re ∧ (windowOperatorKD m V vc vo sep b A z).im = 0) :
    let J := (lift m U V uc uo hUV).toContinuousLinearMap
    let P := J.comp J.adjoint
    ∃ (I : Type u) (_ : Fintype I) (w : I → ℝ) (v : I → Lp ℂ 2 m),
      (∀ i, 0 ≤ w i) ∧ (∀ i, ‖v i‖ = 1) ∧
      (∀ i, ∀ᵐ z ∂m.prod (windowDualMeasure m V vc vo),
        let D := windowOperatorKD m V vc vo sep b (kernelToHS b (rankKernel (v i) (v i)))
        0 ≤ (D z).re ∧ (D z).im = 0) ∧
      P.comp ((hsUnderlying b A).comp P) = ∑ i, w i • rankOne ℂ (v i) (v i) := by
  intro J P
  obtain ⟨I,_,w,H,a,η,hw,hB⟩ := compressed_packet_cone m U V uc uo vc vo sep b chain hUV A ha hA
  let v (i : I) := finitePacket (H i) (a i) (η i)
  have hpos (i : I) := lift_pure_positive m U V uc uo vc vo sep b hUV (v i) (finitePacket_unit _ _ _)
    (packet_pure (H i) (a i) (η i)).1.2.2
  refine ⟨I,inferInstance,w,fun i => J (v i),hw,fun i => (hpos i).1,fun i => (hpos i).2,?_⟩
  let C := (ContinuousLinearMap.compL ℂ _ _ _ J).comp ((ContinuousLinearMap.compL ℂ _ _ _).flip J.adjoint)
  have hh := congrArg C hB
  rw [map_sum] at hh
  change J.comp ((compress m U V uc uo b hUV A).comp J.adjoint) = _ at hh
  calc
    P.comp ((hsUnderlying b A).comp P) = J.comp ((compress m U V uc uo b hUV A).comp J.adjoint) := rfl
    _ = _ := hh.trans (Finset.sum_congr rfl (fun i _ => by
      change C ((w i : ℂ) • rankOne ℂ (v i) (v i)) = _
      rw [map_smul]
      change (w i : ℂ) • J.comp ((rankOne ℂ (v i) (v i)).comp J.adjoint) = _
      rw [rankOne_comp,ContinuousLinearMap.adjoint_adjoint,comp_rankOne]
      rfl))

end Spriet.Eq12
