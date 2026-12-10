module
public import Converse.MixedLift
public import Compact12.StateClosure
@[expose] public section
noncomputable section
open MeasureTheory Set InnerProductSpace
open scoped Classical Topology
namespace Spriet.Compact12
open Eq12 Global

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
/-- Push an operator through a fixed map, by T ↦ S T S*. -/
def pushOp (S : E →L[ℂ] F) : (E →L[ℂ] E) →L[ℂ] (F →L[ℂ] F) :=
  (ContinuousLinearMap.compL ℂ F E F S).comp ((ContinuousLinearMap.compL ℂ F E E).flip S.adjoint)

theorem push_rank (S : E →L[ℂ] F) (x : E) :
    pushOp S (rankOne ℂ x x) = rankOne ℂ (S x) (S x) := by
  change S.comp ((rankOne ℂ x x).comp S.adjoint) = _
  rw [rankOne_comp,ContinuousLinearMap.adjoint_adjoint,comp_rankOne]

theorem push_retract (J : E →ₗᵢ[ℂ] F) (B : E →L[ℂ] E) :
    pushOp J.toContinuousLinearMap.adjoint (pushOp J.toContinuousLinearMap B) = B := by
  let S := J.toContinuousLinearMap
  have h (x : E) : S.adjoint (S x) = x :=
    DFunLike.congr_fun J.adjoint_comp_self x
  apply ContinuousLinearMap.ext
  intro x
  change S.adjoint (S (B (S.adjoint (S.adjoint.adjoint x)))) = _
  rw [ContinuousLinearMap.adjoint_adjoint,h,h]

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable (m : Measure G) [m.IsHaarMeasure] (U V : Subgroup G)
  (uc : IsCompact (U : Set G)) (uo : IsOpen (U : Set G))
  (vc : IsCompact (V : Set G)) (vo : IsOpen (V : Set G))
variable {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 m))
variable [Fintype (Block U V)]

include uc uo vc vo

/-- Lift a finite density including trace one and positivity for the global Haar pair. -/
theorem lift_density (hUV : U ≤ V) (B : FinOp (Block U V)) (hB : B ∈ finiteStates) :
    ∃ T ∈ positiveStates m b, op T = pushOp (lift m U V uc uo hUV).toContinuousLinearMap B := by
  let J := lift m U V uc uo hUV
  let W : OpenWindows G := ⟨V,vc,vo⟩
  let sep := compactOpen_separation m W
  obtain ⟨hpos,htrace,hkd⟩ := hB
  obtain ⟨n,u,hu⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp hpos
  let A := pushOp J.toContinuousLinearMap B
  have hs : HasSum (fun i => rankOne ℂ (J (u i)) (J (u i))) A := by
    have e := (hasSum_fintype (fun i => rankOne ℂ (u i) (u i))).map
      (pushOp J.toContinuousLinearMap) (pushOp J.toContinuousLinearMap).continuous
    simpa only [A,Function.comp_def,push_rank,LinearIsometry.coe_toContinuousLinearMap,← hu] using e
  let T := packTrace A ⟨_,positive_cost _ (hasSum_fintype _).summable hs⟩
  have ht : ∑ i, ‖u i‖^2 = 1 := by
    rw [hu,ContinuousLinearMap.toLinearMap_sum,map_sum] at htrace
    simpa [trace_rankOne,inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow] using congrArg Complex.re htrace
  have hd := trace_series _ (hasSum_fintype _).summable A hs b
  simp only [tsum_fintype,J.norm_map,ht] at hd
  refine ⟨T,⟨⟨positive_of_series _ hs,hd⟩,?_⟩,rfl⟩
  obtain ⟨X,hX,hQ⟩ := lifted_mixed_symbol m U V uc uo vc vo sep b hUV B hpos
  have he : X = hsRep b T := hsRep_unique b hX
  apply (source_window_positive m W b _).mpr
  rw [← he]
  filter_upwards [hQ] with z hz
  change 0 ≤ (windowOperatorKD m V vc vo sep b X z).re ∧ (windowOperatorKD m V vc vo sep b X z).im = 0
  rw [hz]
  split
  · split
    · rename_i hv hχ
      obtain ⟨hr,hi⟩ := hkd (QuotientGroup.mk (⟨z.1,hv⟩ : V)) (restrictFrequency U V z.2 hχ)
      simpa [Complex.mul_re,Complex.mul_im,hi] using
        (mul_nonneg (Nat.cast_nonneg (Fintype.card (Block U V)) : 0 ≤ (_ : ℝ)) hr)
    · simp
  · simp

/-- A finite real linear witness, centered by its pure trace bound, separates the actual
ambient trace-norm closure. Its sign hypothesis is homogeneous on finite rank-one operators. -/
theorem block_witness_obstructs_equation12 (hUV : U ≤ V) (B : FinOp (Block U V)) (hB : B ∈ finiteStates)
    (L : FinOp (Block U V) →L[ℝ] ℝ) (hgap : 0 < L B)
    (hbound : ∀ v : EuclideanSpace ℂ (Block U V),
      (∀ i γ, 0 ≤ (finiteKD (rankOne ℂ v v) i γ).re ∧ (finiteKD (rankOne ℂ v v) i γ).im = 0) →
      L (rankOne ℂ v v) ≤ 0) :
    ∃ T ∈ positiveStates m b, T ∉ closure (convexHull ℝ (pureStates m b)) := by
  let J := lift m U V uc uo hUV
  let W : OpenWindows G := ⟨V,vc,vo⟩
  let C := ((pushOp J.toContinuousLinearMap.adjoint).restrictScalars ℝ).comp traceToOp
  let f := L.comp C
  have hc (A : TraceOperator (Lp ℂ 2 m)) :
      C A = compress m U V uc uo b hUV (hsRep b A) := by
    change J.toContinuousLinearMap.adjoint.comp ((op A).comp J.toContinuousLinearMap.adjoint.adjoint) =
      J.toContinuousLinearMap.adjoint.comp ((hsUnderlying b (hsRep b A)).comp J.toContinuousLinearMap)
    rw [ContinuousLinearMap.adjoint_adjoint,underlying_hsRep]
  have pure : ∀ A ∈ pureStates m b, f A ≤ 0 := by
    intro A ha
    have hwin := (source_window_positive m W b _).mp (pure_mem_states m b ha).2
    obtain ⟨v,_,hrep,_⟩ := ha
    have hop : op A = rankOne ℂ v v := (underlying_hsRep b A).symm.trans
      ((congrArg (hsUnderlying b) hrep).trans (kernelOperator_rankOne v v))
    have he : C A = rankOne ℂ (J.toContinuousLinearMap.adjoint v) (J.toContinuousLinearMap.adjoint v) := by
      change pushOp J.toContinuousLinearMap.adjoint (op A) = _
      rw [hop,push_rank]
    change L (C A) ≤ 0
    rw [he]
    apply hbound
    rw [← he,hc]
    exact finiteKD_compress_positive m U V uc uo vc vo (compactOpen_separation m W) b hUV _ hwin
  let S := {A : TraceOperator (Lp ℂ 2 m) | f A ≤ 0}
  have hclosed : IsClosed S := isClosed_le f.continuous continuous_const
  have hconvex : Convex ℝ S := by
    intro P hp R hr a c ha hc _
    change f (a • P + c • R) ≤ 0
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hp) (mul_nonpos_of_nonneg_of_nonpos hc hr)
  obtain ⟨T,ht,hop⟩ := lift_density m U V uc uo vc vo b hUV B hB
  refine ⟨T,ht,fun hm => ?_⟩
  have h : f T ≤ 0 := closure_minimal (convexHull_min (fun A h => pure A h) hconvex) hclosed hm
  change L (pushOp J.toContinuousLinearMap.adjoint (op T)) ≤ 0 at h
  rw [hop,push_retract] at h
  exact hgap.not_ge h

end Spriet.Compact12
