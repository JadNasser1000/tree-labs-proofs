module
public import BellCutoff.Mixing
public import Mathlib.Analysis.Convex.Combination
@[expose] public section
namespace BellCutoff

/-- For homogeneous coordinates, a facet's saturating vertices span its
kernel. A valid lifted functional which cannot be proportional to the facet
must therefore be strictly positive on at least one saturating vertex. -/
theorem positive_on_vertex {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Finset E) (F G : E →ₗ[ℝ] ℝ) (q : E) (hq : F q ≠ 0)
    (span : Submodule.span ℝ (S : Set E) = LinearMap.ker F)
    (valid : ∀ x ∈ S, 0 ≤ G x) (distinct : ¬ ∃ c : ℝ, ∀ x, G x = c * F x) :
    ∃ x ∈ S, 0 < G x := by
  by_contra! h
  have hle : LinearMap.ker F ≤ LinearMap.ker G := by
    rw [← span, Submodule.span_le]
    exact fun x hx => le_antisymm (h x hx) (valid x hx)
  apply distinct
  refine ⟨G q / F q, fun x => ?_⟩
  have hy : x - (F x / F q) • q ∈ LinearMap.ker F := by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul]
    field_simp
    ring
  have hz := LinearMap.mem_ker.mp (hle hy)
  rw [map_sub, map_smul, smul_eq_mul] at hz
  field_simp at hz ⊢
  linarith

/-- The finite facet perturbation argument. Inputs are the homogeneous
saturating vertices spanning a facet, validity of each lifted deletion test,
and the absence of a proportional lift. The common positive slack and the
admissible quantum mixture are derived internally. -/
theorem indispensable_facet {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Finite ι]
    (Q : Set E) (conv : Convex ℝ Q) (S : Finset E) (hne : S.Nonempty)
    (hS : ∀ x ∈ S, x ∈ Q) (F : E →ₗ[ℝ] ℝ) (D : ι → E →ₗ[ℝ] ℝ)
    (span : Submodule.span ℝ (S : Set E) = LinearMap.ker F)
    (valid : ∀ i x, x ∈ S → 0 ≤ D i x)
    (distinct : ∀ i, ¬ ∃ c : ℝ, ∀ x, D i x = c*F x)
    (q : E) (hq : q ∈ Q) (violation : F q < 0) :
    ∃ x ∈ Q, F x < 0 ∧ ∀ i, 0 < D i x := by
  classical
  let w : ℝ := (S.card : ℝ)⁻¹
  let p := ∑ x ∈ S, w • x
  have hw : 0 < w := by
    apply inv_pos.mpr
    exact_mod_cast Finset.card_pos.mpr hne
  have hn : (S.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_ne_zero
  have mass : ∑ _x ∈ S, w = 1 := by simp [w, hn]
  have hp : p ∈ Q := conv.sum_mem (fun _ _ => hw.le) mass hS
  have hf : F p = 0 := by
    have sat (x) (hx : x ∈ S) : F x = 0 := by
      apply LinearMap.mem_ker.mp
      rw [← span]
      exact Submodule.subset_span hx
    simp only [p, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_eq_zero fun x hx => by rw [sat x hx, mul_zero]
  have hd (i) : 0 < D i p := by
    obtain ⟨x,hx,hpos⟩ := positive_on_vertex S F (D i) q violation.ne span (valid i) (distinct i)
    simp only [p, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_pos' (fun y hy => mul_nonneg hw.le (valid i y hy))
      ⟨x,hx,mul_pos hw hpos⟩
  exact mix_violating_point Q conv p q hp hq F.toAffineMap (fun i => (D i).toAffineMap)
    hf violation hd

end BellCutoff
