module
public import Compact12.StateClosure
@[expose] public section
noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped Topology ComplexConjugate Classical
namespace Spriet.Compact12
open Global
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def rankProjector (v : E) : TraceOperator E := packTrace (rankOne ℂ v v)
  ⟨_,positive_cost (fun _ : Unit => v) (hasSum_fintype _).summable (by simp)⟩

theorem density_has_traceOperator {B : Type*} [Countable B] (b : HilbertBasis B ℂ E)
    (T : E →L[ℂ] E) (hp : T.IsPositive) (ht : HasSum (fun k => (inner ℂ (b k) (T (b k))).re) 1) :
    ∃ A ∈ densityStates b, op A = T := by
  obtain ⟨u,hu,hr⟩ := positive_expansion b T hp ht
  exact ⟨packTrace T ⟨_,positive_cost _ hu.summable hr⟩,⟨hp,ht⟩,rfl⟩

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable (m : Measure G) [m.IsHaarMeasure] {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 m))

theorem noWindow_states_empty (hw : ¬ Nonempty (OpenWindows G)) : positiveStates m b = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro T hT
  obtain ⟨⟨hp,ht⟩,hq⟩ := hT
  have hs : IsSelfAdjoint (hsUnderlying b (hsRep b T)) := (underlying_hsRep b T).symm ▸ hp.isSelfAdjoint
  have hv := noWindow_kdReal_eq_zero m b hw (hsRep b T) hs (by
    filter_upwards [hq] with z hz
    exact Complex.conj_eq_iff_im.mpr hz.2)
  have hop : op T = 0 := by rw [← underlying_hsRep b T,hv,map_zero]
  simp [hop] at ht
  exact one_ne_zero (ht.unique hasSum_zero)

theorem noWindow_pure_empty (hw : ¬ Nonempty (OpenWindows G)) : pureStates m b = ∅ :=
  eq_empty_of_subset_empty ((noWindow_states_empty m b hw) ▸ (fun _ h => pure_mem_states m b h :
    pureStates m b ⊆ positiveStates m b))

theorem compactOpen_state_mem_closure (W : OpenWindows G) (chain : windowChain (G := G))
    {A : TraceOperator (Lp ℂ 2 m)} (hA : A ∈ positiveStates m b) :
    A ∈ closure (convexHull ℝ (pureStates m b)) := by
  obtain ⟨⟨hp,ht⟩,hq⟩ := hA
  have he := underlying_hsRep b A
  obtain ⟨T,hT,hl⟩ := compactOpen_state_approximation m W b chain (hsRep b A)
    (he.symm ▸ hp) ((source_window_positive m W b _).mp hq) (he.symm ▸ ht)
  have lift (n : ℕ) : ∃ Z ∈ convexHull ℝ (pureStates m b), op Z = T n := by
    obtain ⟨K,i,w,v,hw,hv,hg,h₁,e⟩ := hT n
    let z (k : K) := rankProjector (v k)
    have good (k : K) : z k ∈ pureStates m b := by
      have hk : hsRep b (z k) = kernelToHS b (rankKernel (v k) (v k)) :=
        (hsRep_unique b (by exact kernelOperator_rankOne (v k) (v k))).symm
      refine ⟨v k,hv k,hk,?_⟩
      rw [hk]
      filter_upwards [(source_window_positive m W b _).mpr (hg k)] with y hy
      exact ⟨_,hy.1,(Complex.ext rfl (by simpa only [Complex.ofReal_im] using hy.2))⟩
    refine ⟨∑ k, w k • z k,mem_convexHull_of_exists_fintype w z hw h₁ good rfl,?_⟩
    rw [map_sum]
    calc
      _ = ∑ k, w k • op (z k) := Finset.sum_congr rfl (fun k _ => op.map_smul (w k) (z k))
      _ = T n := e.symm
  choose Z hz eq using lift
  apply mem_closure_iff_seq_limit.mpr
  refine ⟨Z,hz,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have normEq (n : ℕ) : ‖Z n - A‖ = Eq12.nuclearNorm (hsUnderlying b (hsRep b A) - T n) := by
    rw [norm_sub_rev,norm_traceOperator,map_sub,he,eq]
  simpa only [normEq] using hl

/-- The sufficient direction of Spriet, arXiv:2507.23628v3, equation (12).
Closure is taken in all trace-class bounded operators with the Schatten one norm. -/
theorem equation12_sufficient (chain : windowChain (G := G)) :
    positiveStates m b = closure (convexHull ℝ (pureStates m b)) := by
  apply Subset.antisymm _ (closure_hull_subset m b)
  by_cases hw : Nonempty (OpenWindows G)
  · exact fun _ h => compactOpen_state_mem_closure m b hw.some chain h
  · rw [noWindow_states_empty m b hw]
    exact empty_subset _

theorem trace_domain_all {B : Type*} [Countable B] (c : HilbertBasis B ℂ E) (T : E →L[ℂ] E) :
    traceClass c T ↔ ∃ S : TraceOperator E, op S = T := by
  rw [traceClass_iff_nuclear]
  exact ⟨fun h => ⟨packTrace T h,rfl⟩,by rintro ⟨S,rfl⟩; exact op_nuclear S⟩

end Spriet.Compact12
