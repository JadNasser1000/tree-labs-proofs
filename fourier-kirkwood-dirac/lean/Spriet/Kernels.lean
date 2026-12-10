module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal ComplexConjugate

namespace Spriet

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y}

/-- The squared L² norm as a real integral; also valid on spaces of infinite measure. -/
theorem l2_norm_sq_integral (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h := MeasureTheory.L2.inner_def (𝕜 := ℂ) f f
  simp only [inner_self_eq_norm_sq_to_K] at h
  simp only [← RCLike.ofReal_pow, integral_ofReal, RCLike.ofReal_inj] at h
  exact h

/-- Square integrability of the elementary rank-one kernel. -/
theorem rankKernel_memLp (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) :
    MemLp (fun z : X × Y => u z.1 * conj (v z.2)) 2 (μ.prod ν) := by
  apply (memLp_two_iff_integrable_sq_norm
    ((Lp.aestronglyMeasurable u).comp_fst.mul
      (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v).comp_snd))).mpr
  have hu := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hv := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  simpa [norm_mul, mul_pow] using hu.mul_prod hv

/-- Kernel representing the continuous rank-one operator |u⟩⟨v|. -/
def rankKernel (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) : Lp ℂ 2 (μ.prod ν) :=
  (rankKernel_memLp u v).toLp _

theorem rankKernel_ae (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) :
    rankKernel u v =ᵐ[μ.prod ν] fun z => u z.1 * conj (v z.2) :=
  (rankKernel_memLp u v).coeFn_toLp

variable [SFinite μ] [SFinite ν]

/-- The reversed second inner product encodes conjugation in the input variable. -/
theorem rankKernel_inner (u u' : Lp ℂ 2 μ) (v v' : Lp ℂ 2 ν) :
    inner ℂ (rankKernel u v) (rankKernel u' v') = inner ℂ u u' * inner ℂ v' v := by
  simp only [MeasureTheory.L2.inner_def]
  rw [← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [rankKernel_ae u v, rankKernel_ae u' v'] with z hz hz'
  simp only [hz, hz', RCLike.inner_apply, map_mul, Complex.conj_conj]
  ring

/-- A row is square integrable for almost every output coordinate. -/
theorem kernel_conj_row_memLp (K : Lp ℂ 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y => conj (K (x, y))) 2 ν := by
  have h := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable K)).mp (Lp.memLp K)
  filter_upwards [(Lp.aestronglyMeasurable K).prodMk_left, h.prod_right_ae] with x hx hxi
  apply (memLp_two_iff_integrable_sq_norm (Complex.continuous_conj.comp_aestronglyMeasurable hx)).mpr
  simpa using hxi

/-- The conjugated row as an actual input-space L² vector, set to zero on bad rows. -/
def kernelRow (K : Lp ℂ 2 (μ.prod ν)) (x : X) : Lp ℂ 2 ν := by
  classical
  exact if h : MemLp (fun y => conj (K (x, y))) 2 ν then h.toLp _ else 0

theorem kernelRow_ae (K : Lp ℂ 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, kernelRow K x =ᵐ[ν] fun y => conj (K (x, y)) := by
  filter_upwards [kernel_conj_row_memLp K] with x hx
  simpa only [kernelRow, dite_eq_left hx] using hx.coeFn_toLp

theorem kernelRow_norm_sq (K : Lp ℂ 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, ‖kernelRow K x‖ ^ 2 = ∫ y, ‖K (x, y)‖ ^ 2 ∂ν := by
  filter_upwards [kernelRow_ae K] with x hx
  rw [l2_norm_sq_integral]
  exact integral_congr_ae (hx.mono fun y hy => by simp [hy])

/-- Applying a row to an input is its Hilbert-space inner product with this conjugated row. -/
theorem kernel_row_pairing (K : Lp ℂ 2 (μ.prod ν)) (f : Lp ℂ 2 ν) :
    ∀ᵐ x ∂μ, (∫ y, K (x, y) * f y ∂ν) = inner ℂ (kernelRow K x) f := by
  filter_upwards [kernelRow_ae K] with x hx
  rw [MeasureTheory.L2.inner_def]
  exact integral_congr_ae (hx.mono fun y hy => by simp [hy, RCLike.inner_apply, mul_comm])

theorem kernel_row_bound (K : Lp ℂ 2 (μ.prod ν)) (f : Lp ℂ 2 ν) :
    ∀ᵐ x ∂μ, ‖∫ y, K (x, y) * f y ∂ν‖ ^ 2 ≤ (∫ y, ‖K (x, y)‖ ^ 2 ∂ν) * ‖f‖ ^ 2 := by
  filter_upwards [kernel_row_pairing K f, kernelRow_norm_sq K] with x h hnorm
  rw [h, ← hnorm, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

/-- Every square-integrable kernel sends L² into L² by the actual integral formula. -/
theorem kernel_output_memLp (K : Lp ℂ 2 (μ.prod ν)) (f : Lp ℂ 2 ν) :
    MemLp (fun x => ∫ y, K (x, y) * f y ∂ν) 2 μ := by
  have hm := ((Lp.aestronglyMeasurable K).mul
    (Lp.aestronglyMeasurable f).comp_snd).integral_prod_right'
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable K)).mp (Lp.memLp K)
  apply (hi.integral_prod_left.mul_const (‖f‖ ^ 2)).mono' (hm.norm.pow 2)
  filter_upwards [kernel_row_bound K f] with x hx
  simpa using hx

def kernelOutput (K : Lp ℂ 2 (μ.prod ν)) (f : Lp ℂ 2 ν) : Lp ℂ 2 μ :=
  (kernel_output_memLp K f).toLp _

theorem kernelOutput_ae (K : Lp ℂ 2 (μ.prod ν)) (f : Lp ℂ 2 ν) :
    kernelOutput K f =ᵐ[μ] fun x => ∫ y, K (x, y) * f y ∂ν :=
  (kernel_output_memLp K f).coeFn_toLp

theorem kernelOutput_row (K : Lp ℂ 2 (μ.prod ν)) (f : Lp ℂ 2 ν) :
    kernelOutput K f =ᵐ[μ] fun x => inner ℂ (kernelRow K x) f :=
  (kernelOutput_ae K f).trans (kernel_row_pairing K f)

theorem kernelOutput_norm_le (K : Lp ℂ 2 (μ.prod ν)) (f : Lp ℂ 2 ν) :
    ‖kernelOutput K f‖ ≤ ‖K‖ * ‖f‖ := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable K)).mp (Lp.memLp K)
  have ho := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (kernelOutput K f))).mp
    (Lp.memLp (kernelOutput K f))
  have hb : ∀ᵐ x ∂μ, ‖kernelOutput K f x‖ ^ 2 ≤ (∫ y, ‖K (x, y)‖ ^ 2 ∂ν) * ‖f‖^2 := by
    filter_upwards [kernelOutput_ae K f, kernel_row_bound K f] with x hx he
    simpa only [hx] using he
  have h := integral_mono_ae ho (hi.integral_prod_left.mul_const _) hb
  rw [← l2_norm_sq_integral, integral_mul_const, ← integral_prod _ hi,
    ← l2_norm_sq_integral, ← mul_pow] at h
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp h

/-- The integral operator on the actual spaces of L² functions. -/
def kernelOperator (K : Lp ℂ 2 (μ.prod ν)) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := kernelOutput K
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [kernelOutput_row K (f+g), kernelOutput_row K f, kernelOutput_row K g,
          Lp.coeFn_add (kernelOutput K f) (kernelOutput K g)] with x hz hf hg ha
        simp only [ha, Pi.add_apply, hz, hf, hg, inner_add_right]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [kernelOutput_row K (c • f), kernelOutput_row K f,
          Lp.coeFn_smul c (kernelOutput K f)] with x hz hf ha
        simp only [RingHom.id_apply, ha, Pi.smul_apply, hz, hf, inner_smul_right, smul_eq_mul] }
    ‖K‖ (kernelOutput_norm_le K)

theorem kernelOperator_apply_ae (K : Lp ℂ 2 (μ.prod ν)) (f : Lp ℂ 2 ν) :
    kernelOperator K f =ᵐ[μ] fun x => ∫ y, K (x, y) * f y ∂ν := kernelOutput_ae K f

theorem kernelOperator_rankOne (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) :
    kernelOperator (rankKernel u v) = InnerProductSpace.rankOne ℂ u v := by
  ext f : 1
  change kernelOutput (rankKernel u v) f = (inner ℂ v f) • u
  apply Lp.ext
  filter_upwards [kernelOutput_ae (rankKernel u v) f, Measure.ae_ae_of_ae_prod (rankKernel_ae u v),
    Lp.coeFn_smul (inner ℂ v f) u] with x hout hk hsm
  rw [hout, hsm]
  simp only [Pi.smul_apply, smul_eq_mul, MeasureTheory.L2.inner_def, RCLike.inner_apply]
  rw [mul_comm, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hk] with y hy
  rw [hy]
  ring

theorem kernel_integrand_integrable (K : Lp ℂ 2 (μ.prod ν)) (f : Lp ℂ 2 ν) :
    ∀ᵐ x ∂μ, Integrable (fun y => K (x, y) * f y) ν := by
  have h := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable K)).mp (Lp.memLp K)
  filter_upwards [(Lp.aestronglyMeasurable K).prodMk_left, h.prod_right_ae] with x hx hi
  exact ((memLp_two_iff_integrable_sq_norm hx).mpr hi).integrable_mul (Lp.memLp f)

theorem kernelOperator_add (K L : Lp ℂ 2 (μ.prod ν)) :
    kernelOperator (K + L) = kernelOperator K + kernelOperator L := by
  ext f : 1
  apply Lp.ext
  filter_upwards [kernelOperator_apply_ae (K+L) f, kernelOperator_apply_ae K f,
    kernelOperator_apply_ae L f, Lp.coeFn_add (kernelOperator K f) (kernelOperator L f),
    Measure.ae_ae_of_ae_prod (Lp.coeFn_add K L), kernel_integrand_integrable K f,
    kernel_integrand_integrable L f] with x hsum hk hl hout ha hi hj
  change (kernelOperator (K + L) f) x = ((kernelOperator K f + kernelOperator L f) x)
  rw [hsum, hout]
  simp only [Pi.add_apply, hk, hl, ← integral_add hi hj]
  apply integral_congr_ae
  filter_upwards [ha] with y hy
  change (K + L) (x,y) * f y = K (x,y) * f y + L (x,y) * f y
  rw [hy]
  exact add_mul _ _ _

theorem kernelOperator_smul (c : ℂ) (K : Lp ℂ 2 (μ.prod ν)) :
    kernelOperator (c • K) = c • kernelOperator K := by
  ext f : 1
  apply Lp.ext
  filter_upwards [kernelOperator_apply_ae (c • K) f, kernelOperator_apply_ae K f,
    Lp.coeFn_smul c (kernelOperator K f), Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c K)]
    with x hsum hk hout ha
  change (kernelOperator (c • K) f) x = ((c • kernelOperator K f) x)
  rw [hsum, hout]
  simp only [Pi.smul_apply, smul_eq_mul, hk, ← integral_const_mul]
  exact integral_congr_ae (ha.mono fun y hy => by simp [hy, mul_assoc])

/-- Continuous linear assignment from the kernel to its bounded operator in operator norm. -/
def kernelTransform : Lp ℂ 2 (μ.prod ν) →L[ℂ] (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ) := by
  let L : Lp ℂ 2 (μ.prod ν) →ₗ[ℂ] (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ) :=
    { toFun := kernelOperator
      map_add' := kernelOperator_add
      map_smul' := kernelOperator_smul }
  refine L.mkContinuous 1 fun K => ?_
  change ‖kernelOperator K‖ ≤ 1 * ‖K‖
  rw [one_mul]
  exact (kernelOperator K).opNorm_le_bound (norm_nonneg K) (kernelOutput_norm_le K)

/-- Parseval for squared coefficients with the vector in the first slot. -/
theorem hilbertBasis_column_parseval {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : HilbertBasis ι ℂ E) (v : E) :
    HasSum (fun i => ‖inner ℂ v (b i)‖ ^ 2) (‖v‖ ^ 2) := by
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (b.repr v)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr.norm_map, b.repr_apply_apply,
    norm_inner_symm (v : E)] using h

/-- Exact Hilbert–Schmidt column norm, with no finite-dimensional assumption. -/
theorem kernelOperator_hasSum (K : Lp ℂ 2 (μ.prod ν)) {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)) :
    HasSum (fun i => ‖kernelOperator K (b i)‖ ^ 2) (‖K‖ ^ 2) := by
  let F := fun i x => ‖kernelOperator K (b i) x‖ ^ 2
  let m := fun x => ∫ y, ‖K (x, y)‖ ^ 2 ∂ν
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable K)).mp (Lp.memLp K)
  have hm : Integrable m μ := hi.integral_prod_left
  have htotal : ∀ᵐ x ∂μ, HasSum (fun i => F i x) (m x) := by
    have hall := (ae_all_iff.mpr (fun i => kernelOutput_row K (b i)))
    filter_upwards [hall, kernelRow_norm_sq K] with x hx hn
    change HasSum (fun i => ‖kernelOutput K (b i) x‖ ^ 2) _
    simp only [hx]
    simpa only [← hn, m] using hilbertBasis_column_parseval b (kernelRow K x)
  have H := hasSum_integral_of_dominated_convergence (F := F) (f := m) F
    (fun i => (Lp.aestronglyMeasurable (kernelOperator K (b i))).norm.pow 2)
    (fun i => Filter.Eventually.of_forall (fun x => by simp [F]))
    (htotal.mono fun _ h => h.summable)
    (hm.congr (htotal.mono fun _ h => h.tsum_eq.symm)) htotal
  have hv : (∫ x, m x ∂μ) = ‖K‖ ^ 2 := by
    rw [l2_norm_sq_integral, integral_prod _ hi]
  simpa only [F, ← l2_norm_sq_integral, hv] using H

end Spriet
