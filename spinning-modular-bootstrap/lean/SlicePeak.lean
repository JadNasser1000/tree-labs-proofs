import Radius

namespace ModularTwelve
open Real MeasureTheory Set
open scoped ENNReal

theorem cardy_weight_interior {α δ x : ℝ} (hα : 2≤α) (hδ : 0≤δ) (hx : δ≤x) :
    cardyWeight α δ x ≤ exp (2*(4*π*α)*x) := by
  let A := 4*π*α
  let k := A*(1-√(1-1/α))
  have hA : 0≤A := by
    dsimp [A]
    have H : 0≤α := by linarith
    positivity
  obtain ⟨hk1,hkA⟩ := cardy_gap_parameter hα
  have hk : 0≤k := zero_le_one.trans hk1
  have per (t : ℝ) (ht : 0≤t) : 0≤chiral A k t ∧ chiral A k t ≤ exp (A*t) := by
    have hl : 0≤(A-k)*t := mul_nonneg (sub_nonneg.mpr hkA) ht
    have hh := Real.cosh_strictMonoOn.monotoneOn hl (mul_nonneg hA ht)
      (mul_le_mul_of_nonneg_right (sub_le_self A hk) ht)
    have he := Real.cosh_add_sinh (A*t)
    have hp := Real.sinh_nonneg_iff.2 (mul_nonneg hA ht)
    constructor
    · exact sub_nonneg.mpr hh
    · unfold chiral
      linarith [cosh_pos ((A-k)*t)]
  have plus := per (x+δ) (by linarith)
  have minus := per (x-δ) (sub_nonneg.mpr hx)
  have H := mul_le_mul plus.2 minus.2 minus.1 (exp_pos _).le
  rw [←Real.exp_add,show A*(x+δ)+A*(x-δ)=2*A*x by ring] at H
  exact H

/-- Obtains the physical peak from the actual normalized inside integral on the selected slice. -/
theorem radius_from_slice_integrals {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g unitStrip)
    (he : ∀ z ∈ unitStrip,g (-z)=g z) {α r δ s₀ : ℝ} (hα : 2≤α)
    (hsup : ∀ z ∈ unitStrip, ‖g z‖≤3600*(4*π*α)) (hδ : 0≤δ) (hδs : δ≤s₀)
    (hsr : s₀≤r) (hr : criticalSlit/2≤r) (hr1 : r<criticalSlit)
    (hin : (∫ x in δ..s₀, ‖g (x:ℂ)‖*cardyWeight α δ x)=1)
    (hout : (∫⁻ x in Ioi s₀,ENNReal.ofReal (‖g (x:ℂ)‖*cardyWeight α δ x)) ≤ 96)
    (hlarge : exp 1 ≤ 4*π*α) :
    criticalSlit-r ≤ radiusCoefficient*(log (4*π*α)/(4*π*α))^(2/3:ℝ) := by
  let A := 4*π*α
  let p := fun x : ℝ => ‖g (x:ℂ)‖*exp (2*A*x)
  have gc : Continuous (fun x : ℝ => g (x:ℂ)) := continuous_iff_continuousAt.mpr
    fun x => (hg _ (by simp [unitStrip] : (x:ℂ)∈unitStrip)).continuousAt.comp Complex.continuous_ofReal.continuousAt
  have cp : Continuous p := gc.norm.mul (by fun_prop)
  obtain ⟨m,hmem,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hδs) cp.continuousOn
  have cw : Continuous (cardyWeight α δ) := by unfold cardyWeight chiral; fun_prop
  have I := intervalIntegral.integral_mono_on (μ:=volume) hδs ((gc.norm.mul cw).intervalIntegrable δ s₀)
    (intervalIntegrable_const (c:=p m)) (fun x hx => (mul_le_mul_of_nonneg_left
      (cardy_weight_interior hα hδ hx.1) (norm_nonneg _)).trans (hmax hx))
  simp only [Pi.mul_apply] at I
  rw [hin,intervalIntegral.integral_const,smul_eq_mul] at I
  have hT : criticalSlit≤1 := by
    have hp := critical_slit_value.1
    have z := Real.self_le_sinh_iff.2 (show 0≤π*criticalSlit/2 by positivity)
    rw [critical_slit_value.2] at z
    linarith only [z,mul_le_mul_of_nonneg_right Real.two_le_pi hp.le]
  have hlen : s₀-δ≤1 := by linarith
  have peak := I.trans (mul_le_of_le_one_left (show 0≤p m by dsimp [p]; positivity) hlen)
  exact cardy_slice_radius hg he hα hsup (hδ.trans hmem.1) (hmem.2.trans hsr) hδ (hδs.trans hsr) hr hr1 peak
    ((lintegral_mono_set (Ioi_subset_Ioi hsr)).trans hout) hlarge

end ModularTwelve
