module
public import Spriet.Kernels

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal ComplexConjugate

namespace Spriet
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- Each unit input vector embeds the whole output space as an isometric column of kernels. -/
def kernelColumn {ι : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)) (i : ι) :
    Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 (μ.prod ν) where
  toFun u := rankKernel u (b i)
  map_add' u v := by
    apply Lp.ext
    filter_upwards [rankKernel_ae (u+v) (b i), rankKernel_ae u (b i), rankKernel_ae v (b i),
      Lp.coeFn_add (rankKernel u (b i)) (rankKernel v (b i)),
      Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add u v)] with z h huv hv ha hx
    rw [h, ha]
    change (u+v) z.1 * _ = rankKernel u (b i) z + rankKernel v (b i) z
    rw [huv, hv, hx]
    exact add_mul _ _ _
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [rankKernel_ae (c • u) (b i), rankKernel_ae u (b i),
      Lp.coeFn_smul c (rankKernel u (b i)),
      Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_smul c u)] with z h hu ha hx
    simp only [RingHom.id_apply]
    rw [h, ha]
    change (c • u) z.1 * _ = c * rankKernel u (b i) z
    rw [hu, hx]
    exact mul_assoc _ _ _
  norm_map' u := by
    change ‖rankKernel u (b i)‖ = ‖u‖
    have h := rankKernel_inner u u (b i) (b i)
    have hv : inner ℂ (b i) (b i) = 1 := by
      classical
      simp [b.orthonormal.norm_eq_one]
    rw [hv, mul_one, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    have he : ‖rankKernel u (b i)‖ ^ 2 = ‖u‖ ^ 2 := by exact_mod_cast h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

/-- Columns with distinct input basis vectors are orthogonal in product L². -/
theorem kernelColumns_orthogonal {ι : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)) :
    OrthogonalFamily ℂ (fun _ : ι => Lp ℂ 2 μ) (kernelColumn b) := by
  intro i j hij u v
  change inner ℂ (rankKernel u (b i)) (rankKernel v (b j)) = 0
  rw [rankKernel_inner, b.orthonormal.inner_eq_zero (Ne.symm hij), mul_zero]

/-- Reconstruction of an actual Hilbert–Schmidt integral kernel from the columns A bᵢ. -/
theorem kernel_reconstruction {ι : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 ν))
    (A : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ) (hs : Summable fun i => ‖A (b i)‖ ^ 2) :
    ∃ K : Lp ℂ 2 (μ.prod ν), HasSum (fun i => rankKernel (A (b i)) (b i)) K ∧
      kernelOperator K = A := by
  classical
  have hsum := ((kernelColumns_orthogonal b).summable_iff_norm_sq_summable
    (fun i => A (b i))).mpr hs
  obtain ⟨K, hK⟩ := hsum
  refine ⟨K, hK, ?_⟩
  apply ContinuousLinearMap.ext_on (s := Set.range b)
  · change ∀ x, x ∈ (Submodule.span ℂ (Set.range b)).topologicalClosure
    simp [b.dense_span]
  rintro _ ⟨j, rfl⟩
  have hEval := (hK.mapL kernelTransform).mapL (ContinuousLinearMap.apply ℂ (Lp ℂ 2 μ) (b j))
  have he (i) : kernelOperator (rankKernel (A (b i)) (b i)) (b j) =
      if i = j then A (b j) else 0 := by
    rw [kernelOperator_rankOne, InnerProductSpace.rankOne_apply, orthonormal_iff_ite.mp b.orthonormal]
    split_ifs with ht
    · simp [ht]
    · simp
  change HasSum (fun i => kernelOperator (rankKernel (A (b i)) (b i)) (b j)) (kernelOperator K (b j)) at hEval
  simp_rw [he] at hEval
  exact hEval.unique (by simpa only [eq_comm] using hasSum_ite_eq j (A (b j)))

/-- The representing kernel is unique, as certified by the column norm identity. -/
theorem kernelOperator_injective {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)) :
    Function.Injective (kernelOperator (μ := μ) (ν := ν)) := by
  intro K L h
  have hzero : kernelOperator (K-L) = 0 := by
    change kernelTransform (K-L) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr h
  have hnorm := kernelOperator_hasSum (K-L) b
  simp [hzero] at hnorm
  have he : ‖K-L‖ ^ 2 = 0 := hnorm.unique hasSum_zero
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (K-L)]))

/-- Equivalence with the square-summability criterion for actual bounded operators. -/
theorem existsUnique_kernel_iff {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 ν))
    (A : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ) :
    (∃! K : Lp ℂ 2 (μ.prod ν), kernelOperator K = A) ↔
      Summable (fun i => ‖A (b i)‖ ^ 2) := by
  constructor
  · rintro ⟨K, rfl, _⟩
    exact (kernelOperator_hasSum K b).summable
  · intro h
    obtain ⟨K, _, hK⟩ := kernel_reconstruction b A h
    exact ⟨K, hK, fun L hL => kernelOperator_injective b (hL.trans hK.symm)⟩

end Spriet
