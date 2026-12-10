import HankelStrip

namespace ModularTwelve
open Real MeasureTheory Set

/-- Vacuum contribution at one numerator, evaluated on one Hankel eigencomponent. -/
noncomputable def cuspVacuumEvaluation (α θ : ℝ) (G : ℂ → ℂ) :=
  G Complex.I-((2*cos θ:ℝ):ℂ)*G (((√(1-1/(2*α)):ℝ):ℂ)*Complex.I)+
    G (((√(1-1/α):ℝ):ℂ)*Complex.I)

private theorem imaginary_strip {α : ℝ} (ha : 2≤α) :
    |(((√(1-1/(2*α)):ℝ):ℂ)*Complex.I).im|≤1 ∧
    |(((√(1-1/α):ℝ):ℂ)*Complex.I).im|≤1 := by
  have ap : 0<α := by linarith
  simp only [Complex.mul_I_im,Complex.ofReal_re,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact ⟨Real.sqrt_le_one.2 (by linarith [one_div_pos.2 (show 0<2*α by positivity)]),
    Real.sqrt_le_one.2 (by linarith [one_div_pos.2 ap])⟩

theorem cusp_vacuum_norm {α B θ : ℝ} (ha : 2≤α) {G : ℂ → ℂ}
    (hb : ∀ z : ℂ,|z.im|≤1 → ‖G z‖≤B) : ‖cuspVacuumEvaluation α θ G‖ ≤ 4*B := by
  let u : ℂ := ((√(1-1/(2*α)):ℝ):ℂ)*Complex.I
  let v : ℂ := ((√(1-1/α):ℝ):ℂ)*Complex.I
  have ib := hb Complex.I (by simp)
  have ub := hb u (imaginary_strip ha).1
  have vb := hb v (imaginary_strip ha).2
  have cf : ‖((2*cos θ:ℝ):ℂ)‖≤2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    exact mul_le_of_le_one_right (by norm_num) (abs_cos_le_one _)
  have mid := mul_le_mul cf ub (norm_nonneg _) (by norm_num : (0:ℝ)≤2)
  have su := norm_sub_le (G Complex.I) (((2*cos θ:ℝ):ℂ)*G u)
  have ad := norm_add_le (G Complex.I-((2*cos θ:ℝ):ℂ)*G u) (G v)
  rw [norm_mul] at su
  change ‖G Complex.I-((2*cos θ:ℝ):ℂ)*G u+G v‖≤_
  linarith only [ib,ub,vb,mid,su,ad]

/-- A signed eigencomponent of a dual cusp pair contributes at most eight times
its strip supremum, regardless of the two numerator phases or the Hankel sign. -/
theorem paired_hankel_vacuum {α a σ τ : ℝ} (hα : 2≤α) (ha : 0≤a) (hσ : |σ|≤1) (hτ : |τ|≤1)
    {g : ℝ → ℝ} (hg : Measurable g) (hi : IntegrableOn (besselMass a g) (Ioi 0))
    (θ φ : ℝ) :
    ‖(σ:ℂ)*cuspVacuumEvaluation α θ (radialHankel a g)+
      (τ:ℂ)*cuspVacuumEvaluation α φ (radialHankel a g)‖ ≤
        16*a*(∫ t in Ioi 0,besselMass a g t) := by
  let G := radialHankel a g
  let B := 2*a*(∫ t in Ioi 0,besselMass a g t)
  have supb := (radial_hankel_strip ha hg hi).2.2
  have coeff (c : ℝ) (hc : |c|≤1) (x : ℝ) : ‖(c:ℂ)*cuspVacuumEvaluation α x G‖≤4*B := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (cusp_vacuum_norm hα supb)
  have K := (norm_add_le ((σ:ℂ)*cuspVacuumEvaluation α θ G) ((τ:ℂ)*cuspVacuumEvaluation α φ G)).trans
    (add_le_add (coeff σ hσ θ) (coeff τ hτ φ))
  apply K.trans_eq
  dsimp [B]; ring

/-- Integrated exterior comparison for a physical cusp eigencomponent dominated by the
constant character on the integer-spin exterior. -/
theorem cusp_exterior_mass {α q r : ℝ} (hα : 2≤α) (hq : 2≤q) (hr : criticalSlit/2≤r)
    {g f₀ : ℝ → ℝ} (hg : Measurable g) (hdom : ∀ t∈Ioi r,|g t|≤2*f₀ t)
    (hi : IntegrableOn (fun t => f₀ t*radialVacuum α t*t) (Ioi r)) :
    let A := 4*π*α
    let D := 2*exp (-(A*criticalSlit/4))/radialConstant
    IntegrableOn (besselMass (A/q) g) (Ioi r) ∧
      (∫ t in Ioi r,besselMass (A/q) g t) ≤ D*(∫ t in Ioi r,f₀ t*radialVacuum α t*t) := by
  let A := 4*π*α
  let e := exp (-(A*criticalSlit/4))/radialConstant
  let V := fun t => f₀ t*radialVacuum α t*t
  have ep : 0≤e := div_nonneg (exp_pos _).le radial_constant_pos.le
  have mt : Continuous radialI := by
    -- The angular integral varies continuously on each compact neighborhood.
    apply continuous_iff_continuousAt.2
    intro x
    have pp : (0:ℝ)≤2*π := by positivity
    have eq : radialI=(fun w : ℝ => (∫ θ in Ioc (0:ℝ) (2*π),exp (w*cos θ))/(2*π)) := by
      funext w; rw [radialI, intervalIntegral.integral_of_le pp]
    rw [eq]
    apply ContinuousAt.div_const
    apply continuousAt_of_dominated (bound:=fun _ => exp (|x|+1))
      (Filter.Eventually.of_forall (fun w => (show Continuous (fun θ : ℝ => exp (w*cos θ)) by fun_prop).aestronglyMeasurable))
    · filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with w hw
      filter_upwards with θ
      rw [Real.norm_of_nonneg (exp_pos _).le]
      apply Real.exp_le_exp.2
      have h := abs_add_le (w-x) x
      rw [sub_add_cancel] at h
      have B := Metric.mem_ball.mp hw
      rw [Real.dist_eq] at B
      exact (le_abs_self _).trans ((abs_mul w (cos θ)).le.trans (by
        linarith only [mul_le_of_le_one_right (abs_nonneg w) (abs_cos_le_one θ),h,B]))
    · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    · filter_upwards with θ
      fun_prop
  have meas : Measurable (besselMass (A/q) g) := by unfold besselMass; fun_prop
  have point (t : ℝ) (ht : r<t) : ‖besselMass (A/q) g t‖≤(2*e)*V t := by
    have t0 : 0≤t := by linarith [critical_slit_value.1]
    have g0 : 0≤f₀ t := by linarith only [hdom t ht,abs_nonneg (g t)]
    have bp := (radial_i_bounds (show 0≤2*(A/q)*t by dsimp [A]; positivity)).1
    have B := cusp_weight_suppression hα (hr.trans ht.le) hq
    change radialI (2*(A/q)*t)≤e*radialVacuum α t at B
    unfold besselMass
    rw [Real.norm_of_nonneg (by positivity)]
    have m := mul_le_mul (hdom t ht) B bp.le (by positivity : 0≤2*f₀ t)
    dsimp [V]
    nlinarith only [mul_le_mul_of_nonneg_right m t0]
  have aep := ae_restrict_of_forall_mem (μ:=volume) (measurableSet_Ioi (a:=r)) point
  have int := hi.const_mul (2*e)
  have bint := int.mono' meas.aestronglyMeasurable aep
  have bd := integral_mono_ae bint int (aep.mono (fun t ht => (le_abs_self _).trans ht))
  refine ⟨bint,?_⟩
  rw [integral_const_mul] at bd
  exact bd.trans_eq (by dsimp [e]; ring)

end ModularTwelve
