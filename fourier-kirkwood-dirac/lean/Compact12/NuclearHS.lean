module
public import Compact12.Stabilizer
public import Global.OperatorNorms
@[expose] public section
noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped Topology Classical
namespace Spriet.Compact12
variable {X : Type*} [MeasurableSpace X] {m : Measure X} [SFinite m]
variable {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 m))

theorem rankKernel_norm (u v : Lp ℂ 2 m) : ‖rankKernel u v‖ = ‖u‖*‖v‖ := by
  have h := rankKernel_inner u u v v
  simp only [inner_self_eq_norm_sq_to_K] at h
  have hr : ‖rankKernel u v‖^2 = ‖u‖^2*‖v‖^2 := by exact_mod_cast h
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  simpa only [mul_pow] using hr

theorem nuclear_kernel {T : Lp ℂ 2 m →L[ℂ] Lp ℂ 2 m} {c : ℝ} (h : c ∈ Eq12.nuclearCosts T) :
    ∃ K : Lp ℂ 2 (m.prod m), kernelOperator K = T ∧ ‖K‖ ≤ c := by
  obtain ⟨I,_,u,v,hc,ht,rfl⟩ := h
  have hn : Summable (fun i => ‖rankKernel (u i) (v i)‖) := by simpa only [rankKernel_norm] using hc
  let K := ∑' i, rankKernel (u i) (v i)
  have hk := hn.of_norm.hasSum.mapL (kernelTransform (μ := m) (ν := m))
  change HasSum (fun i => kernelOperator (rankKernel (u i) (v i))) (kernelOperator K) at hk
  simp only [kernelOperator_rankOne] at hk
  refine ⟨K,hk.unique ht,?_⟩
  simpa only [rankKernel_norm] using norm_tsum_le_tsum_norm hn

theorem hs_le_nuclear (A : HSOperators m b) (h : (Eq12.nuclearCosts (hsUnderlying b A)).Nonempty) :
    ‖A‖ ≤ Eq12.nuclearNorm (hsUnderlying b A) := by
  apply le_csInf h
  intro c hc
  obtain ⟨K,hK,hc'⟩ := nuclear_kernel hc
  have he : kernelIsometry b K = A := Subtype.ext ((kernelIsometry_underlying b K).trans hK)
  rw [← he,LinearIsometryEquiv.norm_map]
  exact hc'

theorem state_has_hs (T : Lp ℂ 2 m →L[ℂ] Lp ℂ 2 m) (hp : T.IsPositive)
    (ht : HasSum (fun k => (inner ℂ (b k) (T (b k))).re) 1) :
    ∃ A : HSOperators m b, hsUnderlying b A = T := by
  obtain ⟨u,hu,hr⟩ := Global.positive_expansion b T hp ht
  obtain ⟨K,hK,_⟩ := nuclear_kernel (Global.positive_cost u hu.summable hr)
  exact ⟨kernelIsometry b K,(kernelIsometry_underlying b K).trans hK⟩
end Spriet.Compact12
