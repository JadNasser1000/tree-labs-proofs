module
public import Global.OperatorNorms
public import Mathlib.Analysis.Normed.Operator.Extend
@[expose] public section
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology Classical
namespace Spriet.Compact12
open Global
variable {E B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (b : HilbertBasis B ℂ E)

/-- Positive square root of the actual operator T* T. -/
def modulus (T : E →L[ℂ] E) := CFC.sqrt (T.adjoint.comp T)

theorem modulus_positive (T : E →L[ℂ] E) : (modulus T).IsPositive :=
  ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg _)

theorem modulus_isometric_on_images (T : E →L[ℂ] E) (x : E) : ‖modulus T x‖ = ‖T x‖ := by
  let S := modulus T
  have sa : S.adjoint = S := (modulus_positive T).isSelfAdjoint.star_eq
  have h : S (S x) = T.adjoint (T x) := DFunLike.congr_fun
    (CFC.sqrt_mul_sqrt_self (T.adjoint.comp T) (show 0 ≤ star T * T from star_mul_self_nonneg T)) x
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖S x‖^2 = _
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ)]
  rw [← ContinuousLinearMap.adjoint_inner_right,sa,h,ContinuousLinearMap.adjoint_inner_right]

theorem contraction_factor (S T : E →L[ℂ] E) (h : ∀ x, ‖S x‖ ≤ ‖T x‖) :
    ∃ C : E →L[ℂ] E, (∀ x, ‖C x‖ ≤ ‖x‖) ∧ C.comp T = S := by
  let M := (LinearMap.range T.toLinearMap).topologicalClosure
  let : CompleteSpace M := (LinearMap.range T.toLinearMap).isClosed_topologicalClosure.isComplete.completeSpace_coe
  let e := T.toLinearMap.codRestrict M (fun x => Submodule.le_topologicalClosure _ ⟨x,rfl⟩)
  have hd : DenseRange e :=
    ((denseRange_inclusion_iff (s := range T) subset_closure).2 subset_rfl).comp
      rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)
  let L := S.toLinearMap.extendOfNorm e
  have h' (x : E) : ‖S.toLinearMap x‖ ≤ 1 * ‖e x‖ := by rw [one_mul]; exact h x
  refine ⟨L.comp M.orthogonalProjectionOnto,fun x => ?_,?_⟩
  · exact (S.toLinearMap.norm_extendOfNorm_apply_le hd 1 h' _).trans (by
      rw [one_mul]
      exact M.norm_orthogonalProjectionOnto_apply_le x)
  · apply ContinuousLinearMap.ext
    intro x
    change L (M.orthogonalProjectionOnto (e x : E)) = S x
    rw [M.orthogonalProjectionOnto_mem_subspace_eq_self]
    exact S.toLinearMap.extendOfNorm_eq hd ⟨1,h'⟩ x

omit [CompleteSpace E] in
theorem contraction_cost (C T : E →L[ℂ] E) (hC : ∀ x, ‖C x‖ ≤ ‖x‖) {t : ℝ}
    (ht : t ∈ Eq12.nuclearCosts T) : ∃ r ∈ Eq12.nuclearCosts (C.comp T), r ≤ t := by
  obtain ⟨I,_,u,v,hc,hr,rfl⟩ := ht
  have hle (i : I) : ‖C (u i)‖*‖v i‖ ≤ ‖u i‖*‖v i‖ := mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  have hs := hc.of_nonneg_of_le (fun i => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hle
  have he := hr.mapL (ContinuousLinearMap.compL ℂ E E E C)
  change HasSum (fun i => C.comp (rankOne ℂ (u i) (v i))) _ at he
  simp only [comp_rankOne] at he
  exact ⟨_,⟨I,inferInstance,fun i => C (u i),v,hs,he,rfl⟩,hs.tsum_le_tsum hle hc⟩

omit [CompleteSpace E] in
theorem contraction_ideal (C T : E →L[ℂ] E) (hC : ∀ x, ‖C x‖ ≤ ‖x‖) (hn : (Eq12.nuclearCosts T).Nonempty) :
    (Eq12.nuclearCosts (C.comp T)).Nonempty ∧ Eq12.nuclearNorm (C.comp T) ≤ Eq12.nuclearNorm T := by
  obtain ⟨t,ht⟩ := hn
  obtain ⟨r,hr,_⟩ := contraction_cost C T hC ht
  refine ⟨⟨r,hr⟩,le_csInf ⟨t,ht⟩ ?_⟩
  intro c hc
  obtain ⟨k,hk,hle⟩ := contraction_cost C T hC hc
  exact (csInf_le ⟨0,Eq12.nuclear_costs_nonneg _⟩ hk).trans hle

omit [CompleteSpace E] in
theorem positive_summable_diag (T : E →L[ℂ] E) (hp : T.IsPositive) (hn : (Eq12.nuclearCosts T).Nonempty) :
    Summable (fun k => (inner ℂ (b k) (T (b k))).re) := by
  obtain ⟨_,I,_,u,v,hc,hr,rfl⟩ := hn
  apply summable_of_sum_le (fun k => hp.re_inner_nonneg_right _) (c := ∑' i, ‖u i‖*‖v i‖)
  intro s
  have h := hasSum_le (fun k => finiteTrace_rankOne_le b s (u k) (v k)) (hr.mapL (finiteTrace b s)) hc.hasSum
  change finiteTrace b s T ≤ _ at h
  unfold finiteTrace at h
  rw [sum_apply] at h
  exact h

theorem sqrt_expansion_general (T : E →L[ℂ] E) (ha : T.IsPositive) {t : ℝ}
    (ht : HasSum (fun k => (inner ℂ (b k) (T (b k))).re) t) :
    HasSum (fun k => ‖CFC.sqrt T (b k)‖^2) t ∧
    HasSum (fun k => rankOne ℂ (CFC.sqrt T (b k)) (CFC.sqrt T (b k))) T := by
  let S := CFC.sqrt T
  have sa : S.adjoint = S := (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)).isSelfAdjoint.star_eq
  have sq (x : E) : S (S x) = T x := DFunLike.congr_fun (CFC.sqrt_mul_sqrt_self T (ContinuousLinearMap.nonneg_iff_isPositive.mpr ha)) x
  have diag (x : E) : ‖S x‖^2 = (inner ℂ x (T x)).re := by
    rw [← sq,← sa,ContinuousLinearMap.adjoint_inner_right,sa]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) (S x)).symm
  have hc : HasSum (fun k => ‖S (b k)‖^2) t := by simpa only [diag] using ht
  have hr : Summable (fun k => rankOne ℂ (S (b k)) (S (b k))) := hc.summable.of_norm_bounded (by simp [pow_two])
  refine ⟨hc,?_⟩
  convert hr.hasSum using 1
  ext x
  have l := hr.hasSum.mapL (ContinuousLinearMap.apply ℂ E x)
  have r := (b.hasSum_repr (S x)).mapL S
  change HasSum (fun k => rankOne ℂ (S (b k)) (S (b k)) x) _ at l
  simp only [rankOne_apply,← ContinuousLinearMap.adjoint_inner_right,sa] at l
  simp only [HilbertBasis.repr_apply_apply,map_smul,sq] at r
  exact r.unique l

/-- The usual positive trace of sqrt(T* T), whenever its basis diagonal is summable. -/
def schattenOne (T : E →L[ℂ] E) := ∑' k, (inner ℂ (b k) (modulus T (b k))).re

def traceClass (T : E →L[ℂ] E) := Summable fun k => (inner ℂ (b k) (modulus T (b k))).re

theorem traceClass_iff_nuclear [Countable B] (T : E →L[ℂ] E) :
    traceClass b T ↔ (Eq12.nuclearCosts T).Nonempty := by
  obtain ⟨C,hC,e⟩ := contraction_factor T (modulus T) (fun x => (modulus_isometric_on_images T x).symm.le)
  obtain ⟨D,hD,f⟩ := contraction_factor (modulus T) T (fun x => (modulus_isometric_on_images T x).le)
  constructor
  · intro ht
    obtain ⟨h₁,h₂⟩ := sqrt_expansion_general b _ (modulus_positive T) ht.hasSum
    exact e ▸ (contraction_ideal C _ hC ⟨_,positive_cost _ h₁.summable h₂⟩).1
  · intro ht
    exact positive_summable_diag b _ (modulus_positive T) (f ▸ (contraction_ideal D T hD ht).1)

theorem nuclearNorm_eq_schattenOne [Countable B] (T : E →L[ℂ] E) (ht : traceClass b T) :
    Eq12.nuclearNorm T = schattenOne b T := by
  have hn := (traceClass_iff_nuclear b T).mp ht
  obtain ⟨C,hC,e⟩ := contraction_factor T (modulus T) (fun x => (modulus_isometric_on_images T x).symm.le)
  obtain ⟨D,hD,f⟩ := contraction_factor (modulus T) T (fun x => (modulus_isometric_on_images T x).le)
  have hD' := contraction_ideal D T hD hn
  rw [f] at hD'
  have hC' := (contraction_ideal C _ hC hD'.1).2
  rw [e] at hC'
  obtain ⟨h₁,h₂⟩ := sqrt_expansion_general b _ (modulus_positive T) ht.hasSum
  exact (le_antisymm hC' hD'.2).trans ((positive_nuclearNorm b _ h₁.summable h₂).trans h₁.tsum_eq)
end Spriet.Compact12
