module

public import Spriet.Rectangles
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

open Set Filter MeasureTheory Submodule
open scoped ComplexConjugate ENNReal

namespace Spriet

/-- A vector with real complex Hilbert-basis coordinates is a norm limit of real finite sums. -/
theorem mem_closed_real_span_of_real_coordinates {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (b : HilbertBasis ι ℂ E) (f : E) (h : ∀ i, conj (b.repr f i) = b.repr f i) :
    f ∈ (Submodule.span ℝ (Set.range b)).topologicalClosure := by
  refine mem_closure_of_tendsto (b.hasSum_repr f) (Eventually.of_forall ?_)
  intro s
  apply sum_mem
  intro i _
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp (h i)
  rw [hr]
  change (algebraMap ℝ ℂ r) • b i ∈ Submodule.span ℝ (Set.range b)
  rw [algebraMap_smul]
  exact (Submodule.span ℝ (Set.range b)).smul_mem r (subset_span (Set.mem_range_self i))

/-- Local Fourier synthesis in genuine complex L². A character Hilbert basis and a.e.
conjugate-inversion symmetry give approximation by real sums of the basis vectors. -/
theorem local_character_real_synthesis {ι G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableInv G] (μ : Measure G) [μ.IsInvInvariant]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) (χ : ι → G →* Circle)
    (hb : ∀ i, ∀ᵐ x ∂μ, (b i) x = (χ i x : ℂ)) (f : Lp ℂ 2 μ)
    (hf : ∀ᵐ x ∂μ, f x⁻¹ = conj (f x)) :
    f ∈ (Submodule.span ℝ (Set.range b)).topologicalClosure := by
  apply mem_closed_real_span_of_real_coordinates b f
  intro i
  have heq : b.repr f i = ∫ x, conj (χ i x : ℂ) * f x ∂μ := by
    rw [b.repr_apply_apply, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hb i] with x hx
    simp [hx, RCLike.inner_apply, mul_comm]
  rw [heq]
  exact fourierCoefficient_real μ (χ i) f hf

end Spriet
