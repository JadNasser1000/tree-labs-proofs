import FactoredExtension
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace ModularTwelve
open Real Set Filter MeasureTheory Metric
open scoped Topology

/-- Holomorphy after integration from an integrable local majorant. Cauchy's inequality
supplies a locally uniform derivative bound, including at zeros of the majorant. -/
theorem analytic_integral_on {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (K : ℂ → X → ℂ) {U : Set ℂ} (Uo : IsOpen U)
    (km : ∀ z,AEStronglyMeasurable (K z) μ) (kd : ∀ p,Differentiable ℂ (fun z => K z p))
    {B : X → ℝ} (bi : Integrable B μ) (hb : ∀ᵐ p ∂μ,∀ z ∈ U, ‖K z p‖≤B p) :
    AnalyticOnNhd ℂ (fun z => ∫ p,K z p ∂μ) U := by
  apply DifferentiableOn.analyticOnNhd _ Uo
  intro z hz
  obtain ⟨r,rp,hr⟩ := Metric.isOpen_iff.mp Uo z hz
  let d := r/3
  have dp : 0<d := by dsimp [d]; linarith
  let D := fun w p => deriv (fun v => K v p) w
  have dm : AEStronglyMeasurable (D z) μ := by
    obtain ⟨u,hu⟩ := Filter.exists_seq_tendsto (𝓝[≠] (0:ℂ))
    exact aestronglyMeasurable_of_tendsto_ae atTop
      (f:=fun n p => (u n)⁻¹ • (K (z+u n) p-K z p))
      (fun n => ((km (z+u n)).sub (km z)).const_smul ((u n)⁻¹)) (ae_of_all _ (fun p =>
        ((kd p z).hasDerivAt.tendsto_slope_zero.comp hu)))
  have bound : ∀ᵐ p ∂μ,∀ w ∈ ball z d, ‖D w p‖≤B p/d := by
    filter_upwards [hb] with p hp w hw
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le dp (kd p).diffContOnCl
    intro v hv
    apply hp v (hr _)
    change dist v z < r
    have H := dist_triangle v w z
    rw [mem_sphere.mp hv] at H
    have h := mem_ball.mp hw
    dsimp [d] at H h
    linarith
  have hi := bi.mono' (km z) (hb.mono (fun p hp => hp z hz))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=K) (F':=D) (ball_mem_nhds z dp) (Eventually.of_forall km) hi dm bound (bi.div_const d)
    (ae_of_all _ (fun p w _ => (kd p w).hasDerivAt))
  exact h.2.differentiableAt.differentiableWithinAt

theorem factored_slice_analytic {α : ℝ} (ha : 100≤α) {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    (iw : Integrable (signedCardy α f) quadrantVolume) (δ : ℝ) :
    AnalyticOnNhd ℂ (diagonalSlice (factoredExtension α f) δ) unitStrip := by
  let K := fun (z : ℂ) p => factoredIntegrand α f (z+(δ:ℂ),z-(δ:ℂ)) p
  have kd (p : ℝ × ℝ) : Differentiable ℂ (fun z => K z p) := by
    intro z
    exact ((differentiableAt_const (f p:ℂ)).mul (((factored_cos_analytic _ _ _).differentiableAt).comp z
      (differentiableAt_id.add_const _))).mul (((factored_cos_analytic _ _ _).differentiableAt).comp z
      (differentiableAt_id.sub_const _))
  have h := analytic_integral_on K (U:=unitStrip)
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
    (fun z => (factored_measurable _ hf _).aestronglyMeasurable) kd (iw.abs.const_mul 64)
    (quadrant_ae_nonneg.mono (fun p hp z hz => factored_majorant ha f _ (by simpa using hz.le)
      (by simpa using hz.le) p hp))
  intro z hz
  exact analyticAt_const.mul (h z hz)

end ModularTwelve
