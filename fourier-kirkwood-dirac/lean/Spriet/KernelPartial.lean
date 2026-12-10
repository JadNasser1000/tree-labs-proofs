module
public import Spriet.KernelIdeal
public import Mathlib.Analysis.Fourier.LpSpace

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal

namespace Spriet
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
variable {μ : Measure X} {ν : Measure Y} {τ : Measure Z} {ι : Type*}

/-- Move an input basis to the target of a unitary. -/
def transportedBasis (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)) (F : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 τ) :
    HilbertBasis ι ℂ (Lp ℂ 2 τ) := ⟨F.symm.trans b.repr⟩

theorem transportedBasis_apply (b : HilbertBasis ι ℂ (Lp ℂ 2 ν))
    (F : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 τ) (i : ι) : transportedBasis b F i = F (b i) := rfl

/-- Unitary change of input of a Hilbert–Schmidt operator, using the actual composition. -/
def changeHSInput (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)) (F : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 τ) :
    HSOperators μ b ≃ₗᵢ[ℂ] HSOperators μ (transportedBasis b F) where
  toFun A := ⟨(hsUnderlying b A).comp F.symm.toContinuousLinearEquiv.toContinuousLinearMap, by
    change Memℓp (fun i => hsUnderlying b A (F.symm (transportedBasis b F i))) 2
    simp only [transportedBasis_apply, F.symm_apply_apply]
    exact (show ↥(hsColumnSubmodule μ b) from A).property⟩
  invFun B := ⟨(hsUnderlying (transportedBasis b F) B).comp F.toContinuousLinearEquiv.toContinuousLinearMap, by
    exact (show ↥(hsColumnSubmodule μ (transportedBasis b F)) from B).property⟩
  left_inv A := by
    apply Subtype.ext
    ext f : 1
    change hsUnderlying b A (F.symm (F f)) = hsUnderlying b A f
    rw [F.symm_apply_apply]
  right_inv B := by
    apply Subtype.ext
    ext g : 1
    change hsUnderlying (transportedBasis b F) B (F (F.symm g)) = hsUnderlying (transportedBasis b F) B g
    rw [F.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' A := by
    change ‖hsColumns (transportedBasis b F) _‖ = ‖hsColumns b A‖
    congr 1
    apply lp.ext
    funext i
    change hsUnderlying b A (F.symm (F (b i))) = hsUnderlying b A (b i)
    rw [F.symm_apply_apply]

variable [SFinite μ] [SFinite ν] [SFinite τ] [Countable ι]

/-- Partial change of the conjugate input variable. Its action on conjugated kernel rows
is the supplied unitary F, whose Fourier sign is thereby fixed. -/
def partialKernelUnitary (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)) (F : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 τ) :
    Lp ℂ 2 (μ.prod ν) ≃ₗᵢ[ℂ] Lp ℂ 2 (μ.prod τ) :=
  ((kernelIsometry b).trans (changeHSInput b F)).trans (kernelIsometry (transportedBasis b F)).symm

theorem partialKernelUnitary_operator (b : HilbertBasis ι ℂ (Lp ℂ 2 ν))
    (F : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 τ) (K : Lp ℂ 2 (μ.prod ν)) :
    kernelOperator (partialKernelUnitary b F K) =
      (kernelOperator K).comp F.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  have h := (kernelIsometry (μ := μ) (transportedBasis b F)).apply_symm_apply
    (changeHSInput b F (kernelIsometry b K))
  exact congrArg (hsUnderlying (transportedBasis b F)) h

theorem partialKernelUnitary_rankKernel (b : HilbertBasis ι ℂ (Lp ℂ 2 ν))
    (F : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 τ) (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) :
    partialKernelUnitary b F (rankKernel u v) = rankKernel u (F v) := by
  apply kernelOperator_injective (transportedBasis b F)
  rw [partialKernelUnitary_operator, kernelOperator_rankOne, kernelOperator_rankOne]
  ext g : 1
  change inner ℂ v (F.symm g) • u = inner ℂ (F v) g • u
  rw [← F.inner_map_map v (F.symm g), F.apply_symm_apply]

/-- On almost every conjugated kernel row, the product transform applies F itself. -/
theorem partialKernelUnitary_row (b : HilbertBasis ι ℂ (Lp ℂ 2 ν))
    (F : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 τ) (K : Lp ℂ 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, kernelRow (partialKernelUnitary b F K) x = F (kernelRow K x) := by
  let L := partialKernelUnitary b F K
  have hcol (i : ι) : kernelOutput L (F (b i)) = kernelOutput K (b i) := by
    change kernelOperator (partialKernelUnitary b F K) (F (b i)) = kernelOperator K (b i)
    rw [partialKernelUnitary_operator]
    change kernelOperator K (F.symm (F (b i))) = kernelOperator K (b i)
    rw [F.symm_apply_apply]
  have hrow (i : ι) : (fun x => inner ℂ (kernelRow L x) (F (b i))) =ᵐ[μ]
      fun x => inner ℂ (kernelRow K x) (b i) := by
    have h := (kernelOutput_row L (F (b i))).symm
    rw [hcol] at h
    exact h.trans (kernelOutput_row K (b i))
  filter_upwards [ae_all_iff.mpr hrow] with x hx
  apply (transportedBasis b F).repr.injective
  apply lp.ext
  funext i
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, transportedBasis_apply,
    F.inner_map_map]
  have h := congrArg (starRingEnd ℂ) (hx i)
  simpa only [inner_conj_symm] using h

/-- Changing the auxiliary basis leaves the partial product transform unchanged. -/
theorem partialKernelUnitary_basis_independent {κ : Type*} [Countable κ]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)) (c : HilbertBasis κ ℂ (Lp ℂ 2 ν))
    (F : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 τ) (K : Lp ℂ 2 (μ.prod ν)) :
    partialKernelUnitary b F K = partialKernelUnitary c F K := by
  apply kernelOperator_injective (transportedBasis b F)
  rw [partialKernelUnitary_operator, partialKernelUnitary_operator]

/-- With Mathlib's Fourier convention, this is inverse-sign partial Plancherel on scalar
kernel rows, and forward Plancherel on their conjugates, in a Euclidean variable. -/
def euclideanPartialPlancherel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (b : HilbertBasis ι ℂ (Lp (α := E) ℂ 2)) :
    Lp ℂ 2 (μ.prod (volume : Measure E)) ≃ₗᵢ[ℂ] Lp ℂ 2 (μ.prod (volume : Measure E)) :=
  partialKernelUnitary b (Lp.fourierTransformₗᵢ E ℂ)

/-- A Schwartz input fixes the Euclidean Fourier orientation on test kernels. -/
theorem euclideanPartialPlancherel_schwartz {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (b : HilbertBasis ι ℂ (Lp (α := E) ℂ 2)) (u : Lp ℂ 2 μ) (v : SchwartzMap E ℂ) :
    euclideanPartialPlancherel b (rankKernel u (v.toLp 2)) =
      rankKernel u ((FourierTransform.fourier v).toLp 2) := by
  rw [euclideanPartialPlancherel, partialKernelUnitary_rankKernel]
  exact congrArg (rankKernel u) (SchwartzMap.toLp_fourier_eq v)

end Spriet
