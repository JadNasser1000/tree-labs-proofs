import SlicePeak

namespace ModularTwelve
open Real MeasureTheory Set Filter
open scoped ENNReal

private theorem select_offset {d J : ℝ} (hd : 0≤d) (hd1 : d≤1) (hJ : 0<J)
    (I : ℝ → ℝ) (E : ℝ → ℝ≥0∞)
    (hint : IntegrableOn I (Icc 0 d)) (hem : Measurable E)
    (hI : J/12 < ∫ t in Icc 0 d,I t)
    (hE : (∫⁻ t in Icc 0 d,E t) ≤ ENNReal.ofReal (4*J)) :
    ∃ t ∈ Icc 0 d, J/24<I t ∧ E t ≤ ENNReal.ofReal (96*I t) := by
  let μ := volume.restrict (Icc 0 d)
  have ht : (∫⁻ t,E t ∂μ)≠⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE
  have finite := ae_lt_top hem ht
  have ei := integrable_toReal_of_lintegral_ne_top hem.aemeasurable ht
  have Et : (∫ t,(E t).toReal ∂μ) ≤ 4*J := by
    rw [integral_toReal hem.aemeasurable finite]
    simpa only [ENNReal.toReal_ofReal (show 0≤4*J by positivity)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hE
  by_contra! hn
  have h : ∀ᵐ t ∂μ,I t ≤ J/24 + (E t).toReal/96 := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc 0 d) measurableSet_Icc,finite] with t htd hft
    by_cases hj : J/24 < I t
    · have he := hn t htd hj
      have hr := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hft.ne).2 he
      rw [ENNReal.toReal_ofReal (show 0≤96*I t by have z : 0<I t := lt_trans (by positivity) hj; positivity)] at hr
      linarith
    · linarith [ENNReal.toReal_nonneg (a:=E t)]
  have int := integral_mono_ae hint ((integrable_const (μ:=μ) (J/24)).add (ei.div_const 96)) h
  change (∫ t,I t ∂μ) ≤ ∫ t,J/24+(E t).toReal/96 ∂μ at int
  rw [integral_add (integrable_const _) (ei.div_const _),integral_div 96,integral_const,smul_eq_mul] at int
  have vol : μ.real univ=d := by simp [μ,measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal hd]
  rw [vol] at int
  change J/12 < ∫ t,I t ∂μ at hI
  linarith only [int,hI,Et,mul_le_of_le_one_left (show 0≤J/24 by positivity) hd1]

noncomputable def diskTip (r δ : ℝ) := √(r^2-δ^2)
noncomputable def insideLine (α r : ℝ) (G : ℝ → ℂ → ℂ) (δ : ℝ) :=
  ∫ x in δ..diskTip r δ, ‖G δ (x:ℂ)‖ * cardyWeight α δ x
noncomputable def outsideLine (α r : ℝ) (G : ℝ → ℂ → ℂ) (δ : ℝ) :=
  ∫⁻ x in Ioi (diskTip r δ), ENNReal.ofReal (‖G δ (x:ℂ)‖ * cardyWeight α δ x)

/-- Selects and normalizes a slice from the actual continuum integrals over disk offsets,
then derives the original radius-error exponent. -/
theorem radius_from_disk_offsets {α r J : ℝ} (G : ℝ → ℂ → ℂ) (hα : 2≤α)
    (hr : criticalSlit/2≤r) (hr1 : r<criticalSlit) (hJ : 0<J)
    (hlarge : exp 1≤4*π*α)
    (hg : ∀ δ ∈ Icc 0 (r/√2), AnalyticOnNhd ℂ (G δ) unitStrip)
    (he : ∀ δ ∈ Icc 0 (r/√2), ∀ z ∈ unitStrip, G δ (-z)=G δ z)
    (hbound : ∀ δ ∈ Icc 0 (r/√2), ∀ z ∈ unitStrip, ‖G δ z‖ ≤ 150*(4*π*α)*J)
    (hint : IntegrableOn (insideLine α r G) (Icc 0 (r/√2)))
    (hem : Measurable (outsideLine α r G))
    (hI : J/12 < ∫ δ in Icc 0 (r/√2),insideLine α r G δ)
    (hE : (∫⁻ δ in Icc 0 (r/√2), outsideLine α r G δ) ≤ ENNReal.ofReal (4*J)) :
    criticalSlit-r ≤ radiusCoefficient*(log (4*π*α)/(4*π*α))^(2/3:ℝ) := by
  have hT := critical_slit_value.1
  have r0 : 0≤r := by linarith
  have CT : criticalSlit≤1 := by
    have H := Real.self_le_sinh_iff.2 (show 0≤π*criticalSlit/2 by positivity)
    rw [critical_slit_value.2] at H
    linarith only [H,mul_le_mul_of_nonneg_right Real.two_le_pi hT.le]
  have d0 : 0≤r/√2 := by positivity
  have dr : r/√2≤r := div_le_self r0 (Real.one_le_sqrt.mpr (by norm_num))
  obtain ⟨δ,hδ,hbig,htail⟩ := select_offset d0 (dr.trans (hr1.le.trans CT)) hJ _ _ hint hem hI hE
  let I := insideLine α r G δ
  let g := fun z : ℂ => G δ z / (I:ℂ)
  let s₀ := diskTip r δ
  have hpos : 0<I := lt_trans (by positivity) hbig
  have δ0 := hδ.1
  have p : δ*√2≤r := (le_div_iff₀ (by positivity)).1 hδ.2
  have sq := pow_le_pow_left₀ (mul_nonneg δ0 (Real.sqrt_nonneg _)) p 2
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)] at sq
  have hsq : 0≤r^2-δ^2 := by nlinarith [sq_nonneg δ]
  have δs : δ≤s₀ := (Real.le_sqrt_of_sq_le (by nlinarith only [sq] : δ^2≤r^2-δ^2))
  have sr : s₀≤r := (Real.sqrt_le_iff).2 ⟨r0,sub_le_self _ (sq_nonneg _)⟩
  have norm (x : ℂ) : ‖g x‖=‖G δ x‖/I := by simp [g,Real.norm_eq_abs,abs_of_pos hpos]
  have sup (z : ℂ) (hz : z∈unitStrip) : ‖g z‖≤3600*(4*π*α) := by
    rw [norm,div_le_iff₀ hpos]
    apply (hbound δ hδ z hz).trans
    change J/24<I at hbig
    have hA : 0≤4*π*α := by have h := hα.trans' (by norm_num : (0:ℝ)≤2); positivity
    nlinarith only [mul_nonneg hA (sub_nonneg.mpr hbig.le)]
  have mass : (∫ x in δ..s₀,‖g (x:ℂ)‖*cardyWeight α δ x)=1 := by
    simp_rw [norm,div_mul_eq_mul_div]
    rw [intervalIntegral.integral_div]
    exact div_self hpos.ne'
  have out : (∫⁻ x in Ioi s₀, ENNReal.ofReal (‖g (x:ℂ)‖*cardyWeight α δ x))≤96 := by
    have z (x : ℝ) : ENNReal.ofReal (‖g (x:ℂ)‖*cardyWeight α δ x)=
        ENNReal.ofReal I⁻¹*ENNReal.ofReal (‖G δ (x:ℂ)‖*cardyWeight α δ x) := by
      rw [norm,←ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le)]
      congr 1; ring
    simp_rw [z]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    change ENNReal.ofReal I⁻¹ * outsideLine α r G δ ≤ _
    refine (mul_le_mul_right htail _).trans_eq ?_
    rw [←ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le)]
    change ENNReal.ofReal (I⁻¹*(96*I))=96
    rw [show I⁻¹*(96*I)=96 by field_simp]
    norm_num
  exact radius_from_slice_integrals (g:=g) (hg δ hδ).div_const
    (fun z hz => by simp [g, he δ hδ z hz]) hα sup δ0 δs sr hr hr1 mass out hlarge

end ModularTwelve
