module
public import Global.Exhaustion

@[expose] public section
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology Classical
namespace Spriet.Global
variable {I E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem projection_product (J : I → F →ₗᵢ[ℂ] E) (hJ : IsHilbertSum ℂ (fun _ => F) J) (i j : I) :
    (blockP J i).comp (blockP J j) = if i = j then blockP J j else 0 := by
  apply ContinuousLinearMap.ext
  intro x
  change blockP J i (J j ((J j).toContinuousLinearMap.adjoint x)) = _
  rw [block_on_sector J hJ]
  split <;> rfl

variable {B : Type*} (b : HilbertBasis B ℂ E)
def finiteTrace (s : Finset B) : (E →L[ℂ] E) →L[ℝ] ℝ :=
  ∑ k ∈ s, Complex.reCLM.comp ((coefficient (b k) (b k)).restrictScalars ℝ)

omit [CompleteSpace E] in
theorem finiteTrace_rankOne_le (s : Finset B) (u v : E) :
    finiteTrace b s (rankOne ℂ u v) ≤ ‖u‖*‖v‖ := by
  have h := columns_holder (b.repr u) (b.repr v)
  unfold finiteTrace
  rw [sum_apply]
  calc
    _ ≤ ∑ k ∈ s, ‖b.repr u k‖*‖b.repr v k‖ := by
      apply Finset.sum_le_sum
      intro k _
      change (inner ℂ (b k) (rankOne ℂ u v (b k))).re ≤ _
      rw [rankOne_apply,inner_smul_right]
      apply (Complex.re_le_norm _).trans
      rw [norm_mul,HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,norm_inner_symm v,mul_comm]
    _ ≤ _ := (h.1.sum_le_tsum s (fun _ _ => by positivity)).trans (by simpa only [b.repr.norm_map] using h.2)

omit [CompleteSpace E] in
theorem trace_le_nuclearNorm {T : E →L[ℂ] E} {t : ℝ} (hn : (Eq12.nuclearCosts T).Nonempty)
    (ht : HasSum (fun k => (inner ℂ (b k) (T (b k))).re) t) : t ≤ Eq12.nuclearNorm T := by
  apply le_csInf hn
  rintro z ⟨M,_,u,v,hc,hr,rfl⟩
  apply le_of_tendsto' ht
  intro s
  have h := hasSum_le (fun k => finiteTrace_rankOne_le b s (u k) (v k)) (hr.mapL (finiteTrace b s)) hc.hasSum
  change finiteTrace b s T ≤ _ at h
  unfold finiteTrace at h
  rw [sum_apply] at h
  exact h

include b in
omit [CompleteSpace E] in
theorem positive_nuclearNorm {M : Type*} [Countable M] (u : M → E) {T : E →L[ℂ] E}
    (hs : Summable fun k => ‖u k‖^2) (ht : HasSum (fun k => rankOne ℂ (u k) (u k)) T) :
    Eq12.nuclearNorm T = ∑' k, ‖u k‖^2 := by
  have h := positive_cost u hs ht
  exact le_antisymm (csInf_le ⟨0,Eq12.nuclear_costs_nonneg _⟩ h)
    (trace_le_nuclearNorm b ⟨_,h⟩ (trace_series u hs T ht b))

theorem state_difference_nuclear [Countable B] (A C : E →L[ℂ] E) (ha : A.IsPositive) (hc : C.IsPositive)
    (at₁ : HasSum (fun k => (inner ℂ (b k) (A (b k))).re) 1)
    (ct₁ : HasSum (fun k => (inner ℂ (b k) (C (b k))).re) 1) :
    (Eq12.nuclearCosts (A-C)).Nonempty := by
  obtain ⟨u,hu,hA⟩ := positive_expansion b A ha at₁
  obtain ⟨v,hv,hC⟩ := positive_expansion b C hc ct₁
  let e := (equivShrink.{0} B).symm
  let : Countable (Shrink.{0} B) := e.injective.countable
  have hr : HasSum (fun k : Shrink.{0} B => rankOne ℂ (u (e k)) (u (e k)) + rankOne ℂ (-v (e k)) (v (e k))) (A-C) := by
    have h (k : Shrink.{0} B) : rankOne ℂ (u (e k)) (u (e k)) + rankOne ℂ (-v (e k)) (v (e k)) =
        rankOne ℂ (u (e k)) (u (e k)) - rankOne ℂ (v (e k)) (v (e k)) := by simp [rankOne,sub_eq_add_neg]
    simp only [h]
    exact e.hasSum_iff.mpr (hA.sub hC)
  refine ⟨_,Eq12.nuclear_two_series (u ∘ e) (u ∘ e) (fun k => -v (e k)) (v ∘ e) ?_ ?_ (A-C) hr⟩
  · simp only [Function.comp_apply,← sq]
    exact e.summable_iff.mpr hu.summable
  · simp only [Function.comp_apply,norm_neg,← sq]
    exact e.summable_iff.mpr hv.summable

end Spriet.Global
