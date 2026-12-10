module
public import Compact12.TraceSpace
public import Compact12.CommonKD
@[expose] public section
noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped Topology ComplexConjugate Classical
namespace Spriet.Compact12
open Global
variable {E B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (b : HilbertBasis B ℂ E)
def densityStates : Set (TraceOperator E) :=
  {T | (op T).IsPositive ∧ HasSum (fun k => (inner ℂ (b k) (op T (b k))).re) 1}

def diagEval (k : B) := Complex.reCLM.comp ((coefficient (b k) (b k)).restrictScalars ℝ)

theorem density_convex : Convex ℝ (densityStates b) := by
  intro A hA T hT a c ha hc hsum
  refine ⟨?_,?_⟩
  · change (a • op A + c • op T).IsPositive
    apply ContinuousLinearMap.nonneg_iff_isPositive.mp
    exact add_nonneg (smul_nonneg ha (ContinuousLinearMap.nonneg_iff_isPositive.mpr hA.1))
      (smul_nonneg hc (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT.1))
  · have he := (hA.2.const_smul a).add (hT.2.const_smul c)
    change HasSum (fun k => diagEval b k (op (a • A + c • T))) 1
    simp only [map_add,map_smul]
    have he' : HasSum (fun k => a • diagEval b k (op A) + c • diagEval b k (op T)) (a • (1 : ℝ) + c • (1 : ℝ)) := he
    simpa only [smul_eq_mul,mul_one,hsum] using he'

theorem density_closed : IsClosed (densityStates b) := by
  apply IsSeqClosed.isClosed
  intro f A hf ht
  have hop : Tendsto (fun n => op (f n)) atTop (𝓝 (op A)) := (traceToOp.continuous.tendsto _).comp ht
  have hpos : (op A).IsPositive := by
    apply (ContinuousLinearMap.isPositive_iff_complex _).mpr
    intro x
    let g (T : E →L[ℂ] E) := inner ℂ (T x) x
    have hg : Continuous g := ((ContinuousLinearMap.apply ℂ E x).continuous).inner continuous_const
    have seq := (hg.tendsto _).comp hop
    have re := (Complex.continuous_re.tendsto _).comp seq
    have hn (n : ℕ) := (ContinuousLinearMap.isPositive_iff_complex _).mp (hf n).1 x
    exact ⟨tendsto_nhds_unique ((Complex.continuous_ofReal.tendsto _).comp re)
      ((tendsto_congr' (Eventually.of_forall (fun n => (hn n).1.symm))).mp seq),
      ge_of_tendsto' re (fun n => (hn n).2)⟩
  have hd := (positive_summable_diag b _ hpos (op_nuclear A)).hasSum
  let r := ∑' k, (inner ℂ (b k) (op A (b k))).re
  have lower (S T : TraceOperator E) {s t : ℝ}
      (hs : HasSum (fun k => diagEval b k (op S)) s) (ht' : HasSum (fun k => diagEval b k (op T)) t) :
      s-t ≤ ‖S-T‖ := by
    apply trace_le_nuclearNorm b (op_nuclear (S-T))
    change HasSum (fun k => diagEval b k (op (S-T))) (s-t)
    simpa only [map_sub] using hs.sub ht'
  have hlim : Tendsto (fun n => ‖f n-A‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp ht
  have h₁ : 1-r ≤ 0 := ge_of_tendsto' hlim (fun n => lower (f n) A (hf n).2 hd)
  have h₂ : r-1 ≤ 0 := ge_of_tendsto' hlim (fun n => by
    rw [norm_sub_rev]; exact lower A (f n) hd (hf n).2)
  have hr : r = 1 := by linarith
  exact ⟨hpos,hr ▸ hd⟩

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable (m : Measure G) [m.IsHaarMeasure] {ι : Type*} [Countable ι] (b₀ : HilbertBasis ι ℂ (Lp ℂ 2 m))

def symbolMap := ((sprietKD m b₀).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp (traceToHS b₀)
def positiveSymbols : Set (TraceOperator (Lp ℂ 2 m)) := {T | sourceKDPositive m b₀ (hsRep b₀ T)}

theorem positiveSymbols_closed : IsClosed (positiveSymbols m b₀) := by
  apply IsSeqClosed.isClosed
  intro f A hpos ht
  let Q := symbolMap m b₀
  have hl : Tendsto (fun n => Q (f n)) atTop (𝓝 (Q A)) := (Q.continuous.tendsto _).comp ht
  obtain ⟨ns,_,hns⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
  have hh : ∀ᵐ z ∂m.prod (sprietDualHaar m), ∀ n : ℕ, 0 ≤ (Q (f n) z).re ∧ (Q (f n) z).im = 0 :=
    ae_all_iff.mpr hpos
  filter_upwards [hh,hns] with z hz hc
  exact ⟨ge_of_tendsto' (Complex.continuous_re.continuousAt.tendsto.comp hc) (fun n => (hz (ns n)).1),
    tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hc)
      ((tendsto_congr' (Eventually.of_forall (fun n => (hz (ns n)).2.symm))).mp tendsto_const_nhds)⟩

theorem positiveSymbols_convex : Convex ℝ (positiveSymbols m b₀) := by
  intro A hA T hT a c ha hc _
  let Q := symbolMap m b₀
  change ∀ᵐ z ∂m.prod (sprietDualHaar m), 0 ≤ (Q (a • A + c • T) z).re ∧ (Q (a • A + c • T) z).im = 0
  rw [map_add,map_smul,map_smul]
  filter_upwards [hA,hT,Lp.coeFn_add (a • Q A) (c • Q T),Lp.coeFn_smul a (Q A),Lp.coeFn_smul c (Q T)] with z h₁ h₂ he hm hn
  change 0 ≤ (Q A z).re ∧ (Q A z).im = 0 at h₁
  change 0 ≤ (Q T z).re ∧ (Q T z).im = 0 at h₂
  change (a • Q A + c • Q T) z = (a • Q A) z + (c • Q T) z at he
  rw [he,hm,hn]
  change 0 ≤ (a • (Q A z) + c • (Q T z)).re ∧ (a • (Q A z) + c • (Q T z)).im = 0
  simp only [Complex.add_re,Complex.add_im,Complex.real_smul,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,h₁.2,h₂.2,mul_zero,add_zero]
  exact ⟨add_nonneg (mul_nonneg ha h₁.1) (mul_nonneg hc h₂.1),trivial⟩

def positiveStates := densityStates b₀ ∩ positiveSymbols m b₀
def pureStates : Set (TraceOperator (Lp ℂ 2 m)) := hsRep b₀ ⁻¹' sprietPurePositive m b₀

theorem pure_mem_states {T : TraceOperator (Lp ℂ 2 m)} (hp : T ∈ pureStates m b₀) : T ∈ positiveStates m b₀ := by
  obtain ⟨v,hv,he,hq⟩ := hp
  have hop : op T = rankOne ℂ v v := (underlying_hsRep b₀ T).symm.trans
    ((congrArg (hsUnderlying b₀) he).trans (kernelOperator_rankOne v v))
  have one : finiteAtoms (fun _ : Lp ℂ 2 m => True) 1 (op T) :=
    ⟨PUnit,inferInstance,fun _ => 1,fun _ => v,fun _ => zero_le_one,fun _ => hv,
      fun _ => trivial,by simp,by rw [Fintype.sum_unique]; change op T = (1 : ℝ) • rankOne ℂ v v; rw [one_smul]; exact hop⟩
  refine ⟨finite_atoms_trace b₀ one,?_⟩
  filter_upwards [hq] with z hz
  obtain ⟨r,hr,eq⟩ := hz
  change 0 ≤ (sprietKD m b₀ (hsRep b₀ T) z).re ∧ (sprietKD m b₀ (hsRep b₀ T) z).im = 0
  rw [eq]
  exact ⟨hr,rfl⟩

theorem closure_hull_subset : closure (convexHull ℝ (pureStates m b₀)) ⊆ positiveStates m b₀ :=
  closure_minimal (convexHull_min (fun _ h => pure_mem_states m b₀ h) ((density_convex b₀).inter (positiveSymbols_convex m b₀)))
    ((density_closed b₀).inter (positiveSymbols_closed m b₀))
end Spriet.Compact12
