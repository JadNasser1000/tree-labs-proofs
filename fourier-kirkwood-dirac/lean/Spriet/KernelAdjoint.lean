module
public import Spriet.KernelIdeal
public import Mathlib.Analysis.InnerProductSpace.Adjoint
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ComplexConjugate

namespace Spriet
variable {G : Type*} [MeasurableSpace G] (m : Measure G) [SFinite m]

/-- Transposition and conjugation of a Hilbert–Schmidt kernel. -/
def kernelAdjoint : Lp ℂ 2 (m.prod m) →L[ℝ] Lp ℂ 2 (m.prod m) :=
  (Complex.conjCLE.toContinuousLinearMap.compLpL 2 (m.prod m)).comp
    (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℝ Prod.swap Measure.measurePreserving_swap).toContinuousLinearMap

theorem kernelAdjoint_ae (K : Lp ℂ 2 (m.prod m)) :
    kernelAdjoint m K =ᵐ[m.prod m] fun z => conj (K z.swap) := by
  filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL (p := 2)
    (Lp.compMeasurePreserving Prod.swap Measure.measurePreserving_swap K),
    Lp.coeFn_compMeasurePreserving K Measure.measurePreserving_swap] with z hx hy
  exact hx.trans (congrArg (starRingEnd ℂ) hy)

theorem kernelAdjoint_rankKernel (u v : Lp ℂ 2 m) :
    kernelAdjoint m (rankKernel u v) = rankKernel v u := by
  apply Lp.ext
  filter_upwards [kernelAdjoint_ae m (rankKernel u v),rankKernel_ae v u,
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae (rankKernel_ae u v)] with z hx hy hz
  change rankKernel u v z.swap = _ at hz
  rw [hx,hz,hy,map_mul,Complex.conj_conj]
  exact mul_comm _ _

variable {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 m))
include b in
theorem kernelOperator_adjoint (K : Lp ℂ 2 (m.prod m)) :
    kernelOperator (kernelAdjoint m K) = ContinuousLinearMap.adjoint (kernelOperator K) := by
  let A := kernelOperator K
  obtain ⟨L,hL,he⟩ := kernel_reconstruction b A (kernelOperator_hasSum K b).summable
  have hk : L = K := kernelOperator_injective b he
  subst L
  have h₁ := (hL.mapL (kernelAdjoint m)).mapL kernelTransform
  have h₂ := (hL.mapL kernelTransform).mapL ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  apply h₁.unique
  convert h₂ using 1
  funext i
  change kernelOperator (kernelAdjoint m (rankKernel (A (b i)) (b i))) =
    ContinuousLinearMap.adjoint (kernelOperator (rankKernel (A (b i)) (b i)))
  rw [kernelAdjoint_rankKernel,kernelOperator_rankOne,kernelOperator_rankOne,InnerProductSpace.adjoint_rankOne]
  rfl

/-- A genuine operator is self-adjoint precisely when its kernel is Hermitian almost everywhere. -/
theorem selfAdjoint_iff_kernel (A : HSOperators m b) :
    IsSelfAdjoint (hsUnderlying b A) ↔
    ∀ᵐ z ∂m.prod m, (kernelIsometry b).symm A z.swap = conj ((kernelIsometry b).symm A z) := by
  let K := (kernelIsometry b).symm A
  have hA : kernelOperator K = hsUnderlying b A :=
    (kernelIsometry_underlying b K).symm.trans (congrArg (hsUnderlying b) ((kernelIsometry b).apply_symm_apply A))
  change star (hsUnderlying b A) = hsUnderlying b A ↔ _
  rw [← hA,ContinuousLinearMap.star_eq_adjoint,← kernelOperator_adjoint m b K]
  constructor
  · intro h
    have he := kernelOperator_injective b h
    filter_upwards [kernelAdjoint_ae m K] with z hz
    rw [he] at hz
    exact (Complex.conj_conj _).symm.trans (congrArg (starRingEnd ℂ) hz).symm
  · intro h
    congr 1
    apply Lp.ext
    filter_upwards [kernelAdjoint_ae m K,h] with z ha hb
    exact ha.trans ((congrArg (starRingEnd ℂ) hb).trans (Complex.conj_conj _))
end Spriet
