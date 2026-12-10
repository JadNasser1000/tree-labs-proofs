import ShiftedTrial
import OriginalScope

namespace ModularTwelve
open Real Filter Set
open scoped Topology ENNReal

/-- The four-unit witness shift leaves the physical limiting gap unchanged. -/
theorem shifted_trial_gap_limit :
    Tendsto (fun c : ℝ => ((c-1)/12+seedThreshold (c-1+4))/c) atTop (𝓝 (1/slopeConstant)) := by
  have h := prescribed_band_limit.comp (tendsto_atTop_add_const_right atTop (4:ℝ) tendsto_id)
  have a : Tendsto (fun c : ℝ => 1+4*c⁻¹) atTop (𝓝 1) := by
    simpa using ((tendsto_inv_atTop_zero.const_mul (4:ℝ)).const_add (1:ℝ))
  have b : Tendsto (fun c : ℝ => (1/3:ℝ)*c⁻¹) atTop (𝓝 0) := by simpa using tendsto_inv_atTop_zero.const_mul (1/3:ℝ)
  have L := (h.mul a).sub b
  rw [mul_one,sub_zero] at L
  apply L.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with c hc
  change (((c+4)-1)/12+seedThreshold ((c+4)-1))/(c+4)*(1+4*c⁻¹)-(1/3)*c⁻¹=_
  rw [show c+4-1=c-1+4 by ring]
  have h4 : 0<c+4 := by positivity
  field_simp; ring

theorem continuous_slope_of_shifted_signs (h : ShiftedSigns) :
    Tendsto (fun c : ℝ => c/(continuousSpinGap c).toReal) atTop (𝓝 slopeConstant) := by
  apply continuous_spin_slope_of_attainment
  intro ε he
  have shifts : Tendsto (fun c : ℝ => c-1) atTop atTop := by
    simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right atTop (-1:ℝ) tendsto_id
  have L := shifted_trial_gap_limit.eventually_lt_const (show 1/slopeConstant<1/slopeConstant+ε by linarith)
  filter_upwards [shifts.eventually (shifted_trial_feasible h),L,eventually_ge_atTop (49:ℝ)] with c w l hc
  obtain ⟨ad,rule⟩ := spinless_lift_feasible (by linarith : 2≤(c-1)/24) w
  refine ⟨_,ad,fun p hp => rule p (le_trans ?_ hp)⟩
  have z := (div_lt_iff₀ (show 0<c by linarith)).mp l
  linarith only [z]

private theorem normalized_lower_limit :
    Tendsto (fun c : ℝ => ((c-1)/slopeConstant-cuspGapCoefficient*c^(1/3:ℝ)*(log c)^(2/3:ℝ))/c)
      atTop (𝓝 (1/slopeConstant)) := by
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have a : Tendsto (fun c : ℝ => (log c/c)^(2/3:ℝ)) atTop (𝓝 0) := by
    simpa only [id_eq,Real.zero_rpow (by norm_num : (2/3:ℝ)≠0)] using h.rpow_const (Or.inr (by norm_num : (0:ℝ)≤2/3))
  have b : Tendsto (fun c : ℝ => (1-c⁻¹)/slopeConstant-cuspGapCoefficient*(log c/c)^(2/3:ℝ)) atTop (𝓝 (1/slopeConstant)) := by
    simpa using (((tendsto_const_nhds (x:=(1:ℝ))).sub tendsto_inv_atTop_zero).div_const slopeConstant).sub (a.const_mul cuspGapCoefficient)
  apply b.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with c hc
  have cp : 0<c := zero_lt_one.trans hc
  have eq : c^(1/3:ℝ)*c^(2/3:ℝ)=c := by rw [←Real.rpow_add cp]; norm_num
  have nn : c^(2/3:ℝ)≠0 := (Real.rpow_pos_of_pos cp _).ne'
  have sp : slopeConstant≠0 := by unfold slopeConstant; positivity
  rw [Real.div_rpow (log_nonneg hc.le) cp.le]
  field_simp [cp.ne',nn,sp]
  linear_combination (norm:=ring_nf) cuspGapCoefficient*(log c)^(2/3:ℝ)*slopeConstant*eq

/-- For any fixed or growing system whose period eventually fits below 2α, the
shifted signed estimates give exactly the same optimized slope on all rational cusps. -/
theorem arithmetic_slope_of_shifted_signs (bounds : ShiftedSigns) (P : ℝ → CuspLattice)
    (period : ∀ᶠ c : ℝ in atTop,((P c).L:ℝ)≤2*((c-1)/24)) :
    Tendsto (fun c : ℝ => c/(cuspGap (P c) c).toReal) atTop (𝓝 slopeConstant) := by
  have lp : 0<slopeConstant := by unfold slopeConstant; positivity
  have shifts : Tendsto (fun c : ℝ => c-1) atTop atTop := by
    simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right atTop (-1:ℝ) tendsto_id
  have Ainf : Tendsto (fun c : ℝ => 4*π*((c-1)/24)) atTop atTop := by
    apply ((tendsto_atTop_add_const_right atTop (-1:ℝ) tendsto_id).atTop_mul_const (show 0<4*π/24 by positivity)).congr
    intro c; dsimp; ring
  have bound (ε : ℝ) (he : 0<ε) : ∀ᶠ c : ℝ in atTop,
      cuspGap (P c) c≠⊤ ∧ (cuspGap (P c) c).toReal/c≤1/slopeConstant+ε := by
    have lim := shifted_trial_gap_limit.eventually_lt_const (show 1/slopeConstant<1/slopeConstant+ε by linarith)
    filter_upwards [lim,shifts.eventually (shifted_trial_feasible bounds),Ainf.eventually cusp_large_scale,eventually_ge_atTop (49:ℝ)] with c u est scales hc
    let d := c-1
    let α := d/24
    have ha : 2≤α := by dsimp [α,d]; linarith
    have rule := spinless_cusp_lift (P c) ha scales.2.1 est
    have dp : 0<2*α+seedThreshold (d+4) := by unfold seedThreshold; nlinarith only [ha,mul_nonneg (by dsimp [d]; linarith : 0≤d+4) (sq_nonneg (spinSite (d+4) 0))]
    have ub : cuspGap (P c) c≤ENNReal.ofReal (2*α+seedThreshold (d+4)) := sInf_le ⟨_,⟨dp,rule⟩,rfl⟩
    have finite := (ub.trans_lt ENNReal.ofReal_lt_top).ne
    have b := (ENNReal.le_ofReal_iff_toReal_le finite dp.le).1 ub
    refine ⟨finite, (div_le_div_of_nonneg_right b (by linarith : (0:ℝ)≤c)).trans ?_⟩
    change ((c-1)/12+seedThreshold (c-1+4))/c<_ at u
    change (2*((c-1)/24)+seedThreshold (c-1+4))/c≤_
    rw [show 2*((c-1)/24)=(c-1)/12 by ring]
    exact u.le
  have ratio : Tendsto (fun c : ℝ => (cuspGap (P c) c).toReal/c) atTop (𝓝 (1/slopeConstant)) := by
    apply tendsto_order.2
    constructor
    · intro x hx
      filter_upwards [normalized_lower_limit.eventually_const_lt hx,bound 1 zero_lt_one,arithmetic_gap_lower,period] with c h b lower per
      have M := ENNReal.toReal_mono b.1 (lower (P c) per)
      have low (v : ℝ) : v≤(ENNReal.ofReal v).toReal := by rw [ENNReal.toReal_ofReal']; exact le_max_left _ _
      exact h.trans_le (div_le_div_of_nonneg_right ((low _).trans M) (by linarith only [per,(show (0:ℝ)≤((P c).L:ℝ) by positivity)]))
    · intro x hx
      filter_upwards [bound ((x-1/slopeConstant)/2) (by linarith)] with c h
      exact h.2.trans_lt (by linarith)
  simpa only [inv_div,one_div,inv_inv] using ratio.inv₀ (by positivity)



/-- Both original limits now follow from just the two signed estimates for the
shifted trial. Fourier decay is proved for the trial at the actual target charge. -/
theorem original_slopes_of_shifted_signs (h : ShiftedSigns) {ε : ℝ} (he : 0<ε)
    (Q : ℝ → ℕ) (depth : ∀ᶠ c : ℝ in atTop,(Q c:ℝ)≤(1-ε)*log c) :
    Tendsto (fun c : ℝ => c/(continuousSpinGap c).toReal) atTop (𝓝 slopeConstant) ∧
    Tendsto (fun c : ℝ => c/(cuspGap (fullRationalLattice (Q c)) c).toReal) atTop (𝓝 slopeConstant) := by
  refine ⟨continuous_slope_of_shifted_signs h,arithmetic_slope_of_shifted_signs h _ ?_⟩
  filter_upwards [depth,logarithmic_period_window he] with c bound size
  exact size (Q c) bound

end ModularTwelve
