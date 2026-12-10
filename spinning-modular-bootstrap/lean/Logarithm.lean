import PhysicalSlit

namespace ModularTwelve
open Real Set Complex MeasureTheory Filter
open scoped ENNReal Topology

/-- The negative part of the genuine extended logarithm, with infinite loss at zero. -/
noncomputable def logLoss (z : ℂ) : ℝ≥0∞ :=
  if z = 0 then ⊤ else ENNReal.ofReal (-Real.log ‖z‖)

private theorem truncation (n : ℕ) (z : ℂ) :
    ENNReal.ofReal ((n : ℝ)-clippedLog ((Real.exp n : ℂ)*z)) =
      min (n : ℝ≥0∞) (logLoss z) := by
  by_cases h : z=0
  · simp [h,clippedLog,logLoss]
  · have hx := norm_pos_iff.mpr h
    have hnorm : ‖(Real.exp n : ℂ)*z‖=Real.exp n*‖z‖ := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hlog : Real.log (Real.exp n*‖z‖)=(n:ℝ)+Real.log ‖z‖ := by
      rw [Real.log_mul (Real.exp_pos _).ne' hx.ne', Real.log_exp]
    unfold clippedLog
    rw [hnorm,show logLoss z=ENNReal.ofReal (-Real.log ‖z‖) by simp [logLoss,h]]
    by_cases h1 : Real.exp n*‖z‖≤1
    · have hh := Real.log_nonpos (mul_nonneg (Real.exp_pos _).le hx.le) h1
      rw [hlog] at hh
      have hn : (n:ℝ) ≤ -Real.log ‖z‖ := by linarith
      have ht : (n:ℝ≥0∞) ≤ ENNReal.ofReal (-Real.log ‖z‖) := by simpa using ENNReal.ofReal_le_ofReal hn
      simp [max_eq_left h1,min_eq_left ht]
    · have hlt : 1 ≤ Real.exp n*‖z‖ := le_of_not_ge h1
      have hh := Real.log_nonneg hlt
      rw [hlog] at hh
      have hn : -Real.log ‖z‖ ≤ (n:ℝ) := by linarith
      have ht : ENNReal.ofReal (-Real.log ‖z‖) ≤ (n:ℝ≥0∞) := by simpa using ENNReal.ofReal_le_ofReal hn
      rw [max_eq_right hlt,hlog, min_eq_right ht]
      congr 1
      ring

private theorem sup_nat_min (a : ℝ≥0∞) : (⨆ n : ℕ, min (n : ℝ≥0∞) a) = a := by
  apply le_antisymm (iSup_le fun _ => min_le_right _ _)
  by_contra! h
  have hfin := h.trans_le le_top
  let v := ⨆ n : ℕ, min (n : ℝ≥0∞) a
  obtain ⟨k,hk⟩ := exists_nat_gt v.toReal
  have hvk : v < (k:ℝ≥0∞) := by
    apply (ENNReal.toReal_lt_toReal hfin.ne (by simp)).mp
    simpa using hk
  exact (not_lt_of_ge (le_iSup (fun n : ℕ => min (n:ℝ≥0∞) a) k)) (lt_min hvk h)

/-- Full logarithmic submean on the two unbounded physical slits. The integrated
quantity equals log(1/‖g‖) for a nonzero value of a strip function bounded by 1. -/
theorem normalized_slit_logarithm {g : ℂ → ℂ} (ha : AnalyticOnNhd ℂ g unitStrip)
    (he : ∀ z ∈ unitStrip, g (-z)=g z) (hM : ∀ z ∈ unitStrip, ‖g z‖ ≤ 1)
    {m s : ℝ} (hm : 0 ≤ m) (hms : m<s) :
    (∫⁻ x in Ioi s, logLoss (g x)*ENNReal.ofReal (slitKernel m s x)) ≤ logLoss (g m) := by
  let k := fun x => ENNReal.ofReal (slitKernel m s x)
  let w := fun n : ℕ => fun x : ℝ => min (n:ℝ≥0∞) (logLoss (g x))*k x
  have gc : Continuous (fun x : ℝ => g (x : ℂ)) := continuous_iff_continuousAt.mpr
    fun x => (ha _ (by simp [unitStrip] : (x:ℂ) ∈ unitStrip)).continuousAt.comp Complex.continuous_ofReal.continuousAt
  have hl : Measurable logLoss := by
    unfold logLoss
    apply Measurable.ite
    · exact measurableSet_singleton (0:ℂ)
    · exact measurable_const
    · fun_prop
  have wm (n : ℕ) : Measurable (w n) := by
    have hk : Measurable k := by unfold k slitKernel; fun_prop
    exact (measurable_const.min (hl.comp gc.measurable)).mul hk
  have mono : Monotone w := fun _ _ h x => mul_le_mul_left (min_le_min_right _ (by exact_mod_cast h)) _
  have sup (x : ℝ) : (⨆ n : ℕ, w n x)=logLoss (g x)*k x := by
    simp only [w,← ENNReal.iSup_mul,sup_nat_min]
  change (∫⁻ x in Ioi s, logLoss (g x)*k x) ≤ _
  simp_rw [← sup]
  rw [lintegral_iSup wm mono]
  apply iSup_le
  intro n
  let e := Real.exp (n : ℝ)
  let f := fun z => (e : ℂ)*g z
  have hp : 0 < e := Real.exp_pos _
  have h1 : 1 ≤ e := Real.one_le_exp (by positivity)
  have hf : AnalyticOnNhd ℂ f unitStrip := fun z hz => analyticAt_const.mul (ha z hz)
  have fe : ∀ z ∈ unitStrip, f (-z)=f z := by intro z hz; simp [f,he z hz]
  have fb : ∀ z ∈ unitStrip, ‖f z‖ ≤ e := by
    intro z hz
    simp only [f,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left (hM z hz) hp.le).trans_eq (mul_one _)
  obtain ⟨hint,hi⟩ := physical_slit_deficit hf fe fb hm hms
  have K : Real.log (max 1 e)=(n:ℝ) := by rw [max_eq_right h1, Real.log_exp]
  rw [K] at hint hi
  have hd (x : ℝ) : 0≤(n:ℝ)-clippedLog (f x) := by
    rw [← K]
    exact sub_nonneg.mpr (Real.log_le_log (by positivity : 0 < max 1 ‖f (x:ℂ)‖)
      (max_le_max_left _ (fb _ (by simp [unitStrip]))))
  have hn : 0 ≤ᵐ[volume.restrict (Ioi s)] (fun x : ℝ => ((n:ℝ)-clippedLog (f x))*slitKernel m s x) := by
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro x hx
    have hmc : Real.cosh (π*m)<Real.cosh (π*x) := by
      rw [Real.cosh_lt_cosh,abs_of_nonneg (mul_nonneg Real.pi_pos.le hm),abs_of_nonneg (mul_nonneg Real.pi_pos.le (hm.trans (hms.trans hx).le))]
      exact mul_lt_mul_of_pos_left (hms.trans hx) Real.pi_pos
    exact mul_nonneg (hd x) (by unfold slitKernel; positivity)
  have heq (x : ℝ) : w n x = ENNReal.ofReal (((n:ℝ)-clippedLog (f x))*slitKernel m s x) := by
    rw [ENNReal.ofReal_mul (hd x)]
    exact congrArg (fun z => z*k x) (truncation n (g x)).symm
  simp_rw [heq,← ofReal_integral_eq_lintegral_ofReal hint hn]
  refine (ENNReal.ofReal_le_ofReal hi).trans ?_
  exact (truncation n (g m)).le.trans (min_le_right _ _)

end ModularTwelve
