import Mehler

namespace ModularTwelve
open MeasureTheory Real

private theorem phase_norm (v x : ℝ × ℝ) : ‖planePhase v x‖=1 := by
  simp [planePhase,character,Complex.norm_exp]

private theorem kernel_symm (h : ℝ) (x y : ℝ × ℝ) : mehlerKernel h x y=mehlerKernel h y x := by
  dsimp [mehlerKernel,gaussianFactor]
  ring_nf

private noncomputable def gaussianEnvelope (h : ℝ) (x : ℝ × ℝ) :=
  (1/sinh h)*exp (-π*(sinh h/cosh h)*(x.1^2+x.2^2))

private theorem envelope_integrable {h : ℝ} (hh : 0<h) : Integrable (gaussianEnvelope h) := by
  let b := π*(sinh h/cosh h)
  have bp : 0<b := mul_pos pi_pos (div_pos (sinh_pos_iff.2 hh) (cosh_pos _))
  have I := (integrable_exp_neg_mul_sq bp).mul_prod (integrable_exp_neg_mul_sq bp)
  apply (I.const_mul (1/sinh h)).congr
  filter_upwards with x
  dsimp [gaussianEnvelope,b]; rw [←exp_add]; congr 2; ring

private theorem kernel_bound {h : ℝ} (hh : 0<h) (x y : ℝ × ℝ) :
    ‖(mehlerKernel h x y:ℂ)‖ ≤ gaussianEnvelope h x := by
  have sp := sinh_pos_iff.2 hh
  rw [Complex.norm_real,Real.norm_eq_abs,mehler_factorization hh,abs_of_nonneg (by positivity)]
  apply mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 _)
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pi_pos.le) (div_nonneg (cosh_pos h).le sp.le))
    (add_nonneg (sq_nonneg _) (sq_nonneg _))

noncomputable def planeFourier (f : ℝ × ℝ → ℂ) (v : ℝ × ℝ) :=
  ∫ x,planePhase v x*f x

noncomputable def mehlerSmooth (h : ℝ) (f : ℝ × ℝ → ℂ) (x : ℝ × ℝ) :=
  ∫ y,(mehlerKernel h x y:ℂ)*f y

theorem mehler_smooth_bound {h : ℝ} (hh : 0<h) {f : ℝ × ℝ → ℂ} (hi : Integrable f) (x : ℝ × ℝ) :
    ‖mehlerSmooth h f x‖ ≤ (1/sinh h)*exp (-π*(sinh h/cosh h)*(x.1^2+x.2^2))*(∫ y,‖f y‖) := by
  have B := norm_integral_le_of_norm_le (hi.norm.const_mul (gaussianEnvelope h x))
    (ae_of_all _ (fun y => (norm_mul ((mehlerKernel h x y):ℂ) (f y)).le.trans
      (mul_le_mul_of_nonneg_right (kernel_bound hh x y) (norm_nonneg _))))
  rwa [integral_const_mul] at B

/-- The oscillator smoothing commutes with the plane Fourier transform on integrable
measurable data. Both Fubini exchanges use a Gaussian times the L¹ input. -/
theorem mehler_fourier_commutes {h : ℝ} (hh : 0<h) {f : ℝ × ℝ → ℂ}
    (hf : Measurable f) (hi : Integrable f) (v : ℝ × ℝ) :
    planeFourier (mehlerSmooth h f) v=mehlerSmooth h (planeFourier f) v := by
  let U := fun (x y : ℝ × ℝ) => (mehlerKernel h x y:ℂ)*planePhase v x*f y
  let V := fun (x y : ℝ × ℝ) => (mehlerKernel h x v:ℂ)*planePhase y x*f y
  have iB := (envelope_integrable hh).mul_prod hi.norm
  have ui : Integrable (Function.uncurry U) (volume.prod volume) := by
    apply iB.mono' (by apply Measurable.aestronglyMeasurable; dsimp [Function.uncurry,U,mehlerKernel,gaussianFactor,planePhase,character]; fun_prop)
    filter_upwards with p
    dsimp only [Function.uncurry,U]
    rw [norm_mul,norm_mul,phase_norm,mul_one]
    exact mul_le_mul_of_nonneg_right (kernel_bound hh _ _) (norm_nonneg _)
  have vi : Integrable (Function.uncurry V) (volume.prod volume) := by
    apply iB.mono' (by apply Measurable.aestronglyMeasurable; dsimp [Function.uncurry,V,mehlerKernel,gaussianFactor,planePhase,character]; fun_prop)
    filter_upwards with p
    dsimp only [Function.uncurry,V]
    rw [norm_mul,norm_mul,phase_norm,mul_one]
    exact mul_le_mul_of_nonneg_right (kernel_bound hh _ _) (norm_nonneg _)
  calc
    _ = ∫ x,∫ y,U x y := by
      unfold planeFourier mehlerSmooth
      apply integral_congr_ae
      filter_upwards with x
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      dsimp [U]; ring
    _ = ∫ y,∫ x,U x y := integral_integral_swap ui
    _ = ∫ y,∫ x,V x y := by
      apply integral_congr_ae
      filter_upwards with y
      dsimp [U,V]
      rw [integral_mul_const,integral_mul_const,mehler_plane_fourier h hh y v]
    _ = ∫ x,∫ y,V x y := (integral_integral_swap vi).symm
    _ = _ := by
      unfold mehlerSmooth planeFourier
      apply integral_congr_ae
      filter_upwards with x
      rw [←integral_const_mul,kernel_symm h v x]
      apply integral_congr_ae
      filter_upwards with y
      have e : planePhase y x=planePhase x y := by dsimp [planePhase,character]; ring_nf
      dsimp only [V]; rw [e]; ring

end ModularTwelve
