import CuspComparison
import IntegralAnalytic

namespace ModularTwelve
open Real MeasureTheory Set Metric Filter
open scoped Topology

theorem radial_j_analytic (z : ℂ) : AnalyticAt ℂ radialJ z := by
  let S := Ioc (0:ℝ) (2*π)
  let μ := (volume : Measure ℝ).restrict S
  have : IsFiniteMeasure μ := by dsimp [μ,S]; infer_instance
  let K := fun (w : ℂ) (θ : ℝ) => Complex.cos (w*(cos θ:ℂ))
  have kd (θ : ℝ) : Differentiable ℂ (fun w => K w θ) := fun _ => Complex.differentiableAt_cos.comp _
    (differentiableAt_id.mul_const _)
  have bd (θ : ℝ) (w : ℂ) (hw : w∈ball z 1) : ‖K w θ‖≤cosh (|z.im|+1) := by
    have ds := Complex.abs_im_le_norm (w-z)
    have ws := abs_add_le (w.im-z.im) z.im
    simp only [Complex.sub_im] at ds
    rw [sub_add_cancel] at ws
    rw [Metric.mem_ball,dist_eq_norm] at hw
    apply (cosine_norm_bound _).trans (cosh_le_cosh.2 _)
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,abs_mul,abs_of_nonneg (by positivity : 0≤|z.im|+1)]
    apply (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one θ)).trans
    linarith
  have an := analytic_integral_on K (μ:=μ) (U:=ball z 1) isOpen_ball
    (fun _ => (show Continuous _ by dsimp [K]; fun_prop).aestronglyMeasurable) kd
    (integrable_const (cosh (|z.im|+1))) (ae_of_all _ (fun θ w hw => bd θ w hw))
  have e : radialJ=(fun w : ℂ => (∫ θ,K w θ ∂μ)/((2*π:ℝ):ℂ)) := by
    funext w
    unfold radialJ
    rw [intervalIntegral.integral_of_le (by positivity)]
  rw [e]
  simp only [div_eq_mul_inv]
  exact (an z (mem_ball_self zero_lt_one)).mul analyticAt_const

theorem radial_j_even (z : ℂ) : radialJ (-z)=radialJ z := by simp [radialJ]

noncomputable def radialHankel (a : ℝ) (g : ℝ → ℝ) (z : ℂ) :=
  ((2*a:ℝ):ℂ)*(∫ t in Ioi (0:ℝ),(g t:ℂ)*radialJ (((2*a*t:ℝ):ℂ)*z)*(t:ℂ))

noncomputable def besselMass (a : ℝ) (g : ℝ → ℝ) (t : ℝ) := |g t| * radialI (2*a*t)*t

theorem radial_hankel_strip {a : ℝ} (ha : 0≤a) {g : ℝ → ℝ} (hg : Measurable g)
    (hi : IntegrableOn (besselMass a g) (Ioi 0)) :
    AnalyticOnNhd ℂ (radialHankel a g) unitStrip ∧
    (∀ z,radialHankel a g (-z)=radialHankel a g z) ∧
    ∀ z,|z.im|≤1 → ‖radialHankel a g z‖≤2*a*(∫ t in Ioi 0,besselMass a g t) := by
  let K := fun (z : ℂ) (t : ℝ) => (g t:ℂ)*radialJ (((2*a*t:ℝ):ℂ)*z)*(t:ℂ)
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have bm (t : ℝ) (ht : t∈Ioi (0:ℝ)) (z : ℂ) (hz : |z.im|≤1) : ‖K z t‖≤besselMass a g t := by
    change 0<t at ht
    dsimp only [K,besselMass]
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (radial_j_strip (by have := ht.le; positivity) hz)
      (abs_nonneg _)) ht.le
  have c : Continuous radialJ := continuous_iff_continuousAt.2 fun w => (radial_j_analytic w).continuousAt
  have km (z : ℂ) : AEStronglyMeasurable (K z) μ := by
    apply Measurable.aestronglyMeasurable
    dsimp [K]
    fun_prop
  have kd (t : ℝ) : Differentiable ℂ (fun z => K z t) := fun z =>
    ((differentiableAt_const _).mul ((radial_j_analytic _).differentiableAt.comp z
      (differentiableAt_id.const_mul _))).mul_const _
  have an := analytic_integral_on K (U:=unitStrip)
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const) km kd hi
    ((ae_restrict_mem measurableSet_Ioi).mono (fun t ht z hz => bm t ht z hz.le))
  refine ⟨fun z hz => analyticAt_const.mul (an z hz),?_,?_⟩
  · intro z
    simp only [radialHankel,mul_neg,radial_j_even]
  · intro z hz
    dsimp only [radialHankel]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hi
      ((ae_restrict_mem measurableSet_Ioi).mono (fun t ht => bm t ht z hz))) (by positivity)

end ModularTwelve
