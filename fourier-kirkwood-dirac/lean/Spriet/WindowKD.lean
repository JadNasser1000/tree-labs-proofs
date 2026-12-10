module
public import Spriet.WindowFourierIntegral

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate Classical
namespace Spriet
section phase
variable {X : Type*} [MeasurableSpace X] (k : Measure X) (p : X → Circle) (hp : Measurable (fun x => (p x : ℂ)))

def phaseLp (v : Lp ℂ 2 k) : Lp ℂ 2 k :=
  (show MemLp (fun x => (p x : ℂ) * v x) 2 k from
    (Lp.memLp v).of_le (hp.aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable v)) (Filter.Eventually.of_forall fun x => by simp)).toLp _

theorem phaseLp_ae (v : Lp ℂ 2 k) : phaseLp k p hp v =ᵐ[k] fun x => (p x : ℂ) * v x := by
  unfold phaseLp
  exact MemLp.coeFn_toLp _

/-- Multiplication by a measurable circle-valued phase is an onto L² isometry. -/
def phaseUnitary : Lp ℂ 2 k ≃ₗᵢ[ℂ] Lp ℂ 2 k := by
  let L : Lp ℂ 2 k →ₗᵢ[ℂ] Lp ℂ 2 k :=
    { toFun := phaseLp k p hp
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [phaseLp_ae k p hp (u+v), Lp.coeFn_add u v,
          Lp.coeFn_add (phaseLp k p hp u) (phaseLp k p hp v),
          phaseLp_ae k p hp u, phaseLp_ae k p hp v] with x h h' h'' hu hv
        change phaseLp k p hp (u+v) x = (phaseLp k p hp u + phaseLp k p hp v) x
        rw [h,h',h'']
        change (p x : ℂ) * (u x + v x) = phaseLp k p hp u x + phaseLp k p hp v x
        rw [hu,hv,mul_add]
      map_smul' := fun c v => by
        apply Lp.ext
        filter_upwards [phaseLp_ae k p hp (c • v), Lp.coeFn_smul c v,
          Lp.coeFn_smul c (phaseLp k p hp v), phaseLp_ae k p hp v] with x h h' h'' hv
        change phaseLp k p hp (c • v) x = (c • phaseLp k p hp v) x
        simp [h,h',h'',hv,mul_left_comm]
      norm_map' := fun v => by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [l2_norm_sq_integral, l2_norm_sq_integral]
        apply integral_congr_ae
        filter_upwards [phaseLp_ae k p hp v] with x hx
        simp [hx] }
  apply LinearIsometryEquiv.ofSurjective L
  intro v
  have hpi : Measurable (fun x => ((p x)⁻¹ : Circle) |> (↑· : Circle → ℂ)) := by
    simp only [Circle.coe_inv_eq_conj]
    exact Complex.continuous_conj.measurable.comp hp
  refine ⟨phaseLp k (fun x => (p x)⁻¹) hpi v, ?_⟩
  apply Lp.ext
  filter_upwards [phaseLp_ae k p hp (phaseLp k (fun x => (p x)⁻¹) hpi v),
    phaseLp_ae k (fun x => (p x)⁻¹) hpi v] with x hx hy
  change phaseLp k p hp _ x = v x
  rw [hx,hy,← mul_assoc,← Circle.coe_mul,mul_inv_cancel, Circle.coe_one,one_mul]

theorem phaseUnitary_ae (v : Lp ℂ 2 k) : phaseUnitary k p hp v =ᵐ[k] fun x => (p x : ℂ) * v x :=
  phaseLp_ae k p hp v
end phase

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable (m : Measure G) [m.IsHaarMeasure] (U : Subgroup G)
  (hc : IsCompact (U : Set G)) (ho : IsOpen (U : Set G))
  (sep : ∀ x y : U, x ≠ y → ∃ χ : U →ₜ* Circle, χ x ≠ χ y)
variable {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 m))

omit [T2Space G] [IsTopologicalGroup G] in
theorem kdPhase_measurable : Measurable (fun z : G × (G →ₜ* Circle) => (((z.2 z.1)⁻¹ : Circle) : ℂ)) := by
  let : SecondCountableTopology (G →ₜ* Circle) :=
    (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  exact (continuous_subtype_val.comp (continuous_eval.comp continuous_swap).inv).measurable

/-- Spriet's position/Fourier KD transform of square-integrable kernels: form the
positive-sign partial transform in the second variable and multiply by the conjugate evaluation. -/
def windowKernelKD : Lp ℂ 2 (m.prod m) ≃ₗᵢ[ℂ] Lp ℂ 2 (m.prod (windowDualMeasure m U hc ho)) := by
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  let : SecondCountableTopology (G →ₜ* Circle) :=
    (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  let : (windowDualMeasure m U hc ho).IsHaarMeasure := windowDualMeasure_haar m U hc ho
  exact (partialKernelUnitary b (windowPlancherel m U hc ho sep)).trans
    (phaseUnitary _ _ kdPhase_measurable)

/-- The concrete KD isometry on actual Hilbert–Schmidt operators. -/
def windowOperatorKD : HSOperators m b ≃ₗᵢ[ℂ] Lp ℂ 2 (m.prod (windowDualMeasure m U hc ho)) :=
  (kernelIsometry b).symm.trans (windowKernelKD m U hc ho sep b)

theorem windowKD_integrable_rows (K : Lp ℂ 2 (m.prod m)) :
    ∀ᵐ x ∂m, Integrable (fun y => K (x,y)) m → ∀ᵐ χ ∂windowDualMeasure m U hc ho,
      windowKernelKD m U hc ho sep b K (x,χ) = ∫ y, K (x,y) * (χ (y / x) : ℂ) ∂m := by
  let n := windowDualMeasure m U hc ho
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  let : SecondCountableTopology (G →ₜ* Circle) :=
    (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  let : n.IsHaarMeasure := windowDualMeasure_haar m U hc ho
  let F := windowPlancherel m U hc ho sep
  let P := partialKernelUnitary (μ := m) b F K
  have h := partialFourier_integrable_rows b F (windowPlancherel_integrable m U hc ho sep) K
  have hphase := phaseUnitary_ae (m.prod n) _ kdPhase_measurable P
  filter_upwards [h,Measure.ae_ae_of_ae_prod hphase] with x hx he
  intro hi
  filter_upwards [hx hi,he] with χ hχ heχ
  change phaseUnitary (m.prod n) _ kdPhase_measurable P (x,χ) = _
  rw [heχ,show P (x,χ) = _ from hχ,← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  change (((χ x)⁻¹ : Circle) : ℂ) * (K (x,y) * (χ y : ℂ)) = K (x,y) * (χ (y/x) : ℂ)
  rw [map_div,div_eq_mul_inv,Circle.coe_mul]
  ring

/-- Product-a.e. rank-one formula, valid for arbitrary L² vectors. -/
theorem windowKD_rankOne (u v : Lp ℂ 2 m) :
    windowOperatorKD m U hc ho sep b (kernelToHS b (rankKernel u v)) =ᵐ[m.prod (windowDualMeasure m U hc ho)]
      fun z => conj (z.2 z.1 : ℂ) * (u z.1 * conj (windowPlancherel m U hc ho sep v z.2)) := by
  let n := windowDualMeasure m U hc ho
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  let : SecondCountableTopology (G →ₜ* Circle) :=
    (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  let : n.IsHaarMeasure := windowDualMeasure_haar m U hc ho
  let F := windowPlancherel m U hc ho sep
  change phaseUnitary (m.prod n) _ kdPhase_measurable
    (partialKernelUnitary b F ((kernelIsometry b).symm (kernelIsometry b (rankKernel u v)))) =ᵐ[m.prod n] _
  rw [LinearIsometryEquiv.symm_apply_apply, partialKernelUnitary_rankKernel]
  filter_upwards [phaseUnitary_ae (m.prod n) _ kdPhase_measurable (rankKernel u (F v)),
    rankKernel_ae u (F v)] with z hp hr
  rw [hp,hr,Circle.coe_inv_eq_conj]
end Spriet
