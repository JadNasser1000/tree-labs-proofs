module
public import BellCutoff.Facet
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
@[expose] public section
namespace BellCutoff

/-- Sufficient criterion directly in terms of the deletion maps.
If every restricted quantum point lies in the linear span of the restricted
saturating vertices, a single positive mixture gives local behavior after
every deletion. The normalization functional upgrades signed expansions to
affine expansions; finite positive slack makes every coefficient positive. -/
theorem local_after_deletions {E I V : Type*} {U : I → Type*} [AddCommGroup E] [Module ℝ E]
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℝ (U i)] [Finite I] [Fintype V] [Nonempty V]
    (Q : Set E) (hQ : Convex ℝ Q) (localSet : (i : I) → Set (U i)) (hc : ∀ i, Convex ℝ (localSet i))
    (delete : (i : I) → E →ₗ[ℝ] U i) (vertex : V → E) (q : E) (hq : q ∈ Q)
    (hv : ∀ v, vertex v ∈ Q) (hd : ∀ i v, delete i (vertex v) ∈ localSet i)
    (norm : (i : I) → U i →ₗ[ℝ] ℝ) (hnq : ∀ i, norm i (delete i q) = 1)
    (hnv : ∀ i v, norm i (delete i (vertex v)) = 1)
    (span : ∀ i, delete i q ∈ Submodule.span ℝ (Set.range fun v => delete i (vertex v)))
    (F : E →ₗ[ℝ] ℝ) (hf : ∀ v, F (vertex v) = 0) (viol : F q < 0) :
    ∃ p ∈ Q, F p < 0 ∧ ∀ i, delete i p ∈ localSet i := by
  classical
  have coeff (i) : ∃ w : V → ℝ, (∑ v, w v • delete i (vertex v)) = delete i q :=
    (Submodule.mem_span_range_iff_exists_fun ℝ).1 (span i)
  choose w hw using coeff
  have wsum (i) : ∑ v, w i v = 1 := by
    have h := congrArg (norm i) (hw i)
    simpa [map_sum,hnv,hnq] using h
  let a : ℝ := (Fintype.card V : ℝ)⁻¹
  have ha : 0 < a := by apply inv_pos.mpr; exact_mod_cast Fintype.card_pos
  have mass : ∑ _v : V, a = 1 := by simp [a, Fintype.card_ne_zero]
  let p0 := ∑ v, a • vertex v
  have hp0 : p0 ∈ Q := hQ.sum_mem (fun _ _ => ha.le) mass fun v _ => hv v
  obtain ⟨t,ht,ht1,hs⟩ := common_mixture (fun _ : I × V => a)
      (fun iv => w iv.1 iv.2) (fun _ => ha)
  refine ⟨(1-t) • p0 + t • q, hQ hp0 hq (by linarith) ht.le (by ring), ?_, ?_⟩
  · simpa [p0,map_sum,hf] using mul_neg_of_pos_of_neg ht viol
  · intro i
    have hmass : ∑ v, ((1-t)*a + t*w i v) = 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mass, wsum]
      ring
    have hlocal := (hc i).sum_mem (fun v _ => (hs (i,v)).le) hmass (fun v _ => hd i v)
    convert hlocal using 1
    simp only [p0,map_sum,map_add,map_smul,add_smul,Finset.sum_add_distrib,
      mul_smul, ← Finset.smul_sum,hw]

end BellCutoff
