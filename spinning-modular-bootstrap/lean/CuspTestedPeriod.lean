import CuspArithmetic

namespace ModularTwelve
open Real Set MeasureTheory Filter
open scoped Topology ENNReal

/-- The optimized lower bound under the manuscript period condition at the infimum. -/
theorem arithmetic_gap_lower_at_tested_period : ∀ᶠ c : ℝ in atTop, ∀ P : CuspLattice,ENNReal.ofReal (P.L:ℝ)≤cuspGap P c →
    ENNReal.ofReal ((c-1)/slopeConstant-cuspGapCoefficient*c^(1/3:ℝ)*(log c)^(2/3:ℝ))≤cuspGap P c := by
  have Ainf : Tendsto (fun c : ℝ => 4*π*((c-1)/24)) atTop atTop := by
    have inf := (tendsto_atTop_add_const_right atTop (-1:ℝ) tendsto_id).atTop_mul_const (show 0<4*π/24 by positivity)
    apply inf.congr
    intro c
    dsimp; ring
  filter_upwards [Ainf.eventually cusp_large_scale,eventually_ge_atTop (2401:ℝ)] with c largeScale hc
  intro P hL
  let α := (c-1)/24
  let A := 4*π*α
  have ha : 100≤α := by dsimp [α]; linarith
  have cp : 0<c := by linarith
  have ap : 0<α := by linarith
  have ac : α≤c := by dsimp [α]; linarith
  have aA : α≤A := by dsimp [A]; nlinarith only [mul_le_mul_of_nonneg_right Real.two_le_pi ap.le,ap]
  have Ac : A≤c := by dsimp [A]; nlinarith only [mul_le_mul_of_nonneg_right Real.pi_le_four ap.le,show 24*α=c-1 by dsimp [α]; ring,ap]
  have logA : 0≤log A := Real.log_nonneg (by linarith)
  have lc : 0≤log c := Real.log_nonneg (by linarith)
  have scale : α*(log A/A)^(2/3:ℝ) ≤ c^(1/3:ℝ)*(log c)^(2/3:ℝ) := by
    rw [Real.div_rpow logA (ap.le.trans aA)]
    have pp := Real.rpow_pos_of_pos (ap.trans_le aA) (2/3:ℝ)
    have a2 := Real.rpow_le_rpow ap.le aA (by norm_num : (0:ℝ)≤2/3)
    have l2 := Real.rpow_le_rpow logA (Real.log_le_log (ap.trans_le aA) Ac) (by norm_num : (0:ℝ)≤2/3)
    have a3 := Real.rpow_le_rpow ap.le ac (by norm_num : (0:ℝ)≤1/3)
    have split : α=α^(1/3:ℝ)*α^(2/3:ℝ) := by rw [←Real.rpow_add ap]; norm_num
    rw [mul_div_assoc',div_le_iff₀ pp]
    calc
      α*log A^(2/3:ℝ) = (α^(1/3:ℝ)*log A^(2/3:ℝ))*α^(2/3:ℝ) := by nth_rw 1 [split]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul a3 l2 (by positivity) (by positivity)) a2 (by positivity) (by positivity)
  have leading : (c-1)/slopeConstant=2*α*(1+criticalSlit^2) := by
    unfold slopeConstant criticalSlit
    dsimp [α]
    field_simp [Real.pi_pos.ne',show π^2+4*(log (1+√2))^2≠0 by positivity]
    ring
  have k0 : 0≤cuspGapCoefficient := by
    have t := critical_slit_value.1
    unfold cuspGapCoefficient arithmeticRadiusCoefficient
    exact mul_nonneg ((show 0≤4*criticalSlit by positivity).trans (le_max_right _ _))
      (mul_nonneg (by norm_num) ((by norm_num : (0:ℝ)≤1).trans (le_max_left _ _)))
  apply le_sInf
  rintro _ ⟨Δ,⟨hΔ,test⟩,rfl⟩
  apply ENNReal.ofReal_le_ofReal
  have top : cuspGap P c≤ENNReal.ofReal Δ := sInf_le ⟨Δ,⟨hΔ,test⟩,rfl⟩
  have periodAtTest : (P.L:ℝ)≤Δ := (ENNReal.ofReal_le_ofReal_iff hΔ.le).mp (hL.trans top)
  have h := cusp_feasible_gap_bound P ha hΔ largeScale (Or.inl periodAtTest) test
  rw [leading]
  change 2*α*(1+criticalSlit^2)-cuspGapCoefficient*α*(log A/A)^(2/3:ℝ)≤Δ at h
  linarith only [h,mul_le_mul_of_nonneg_left scale k0]


private theorem tested_lower_slope_limit :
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

/-- Exact reciprocal slope when the period eventually fits at the actual optimized gap. -/
theorem arithmetic_slope_at_tested_period (bounds : ProjectedEstimates) (P : ℝ → CuspLattice)
    (period : ∀ᶠ c : ℝ in atTop,ENNReal.ofReal ((P c).L:ℝ)≤cuspGap (P c) c) :
    Tendsto (fun c : ℝ => c/(cuspGap (P c) c).toReal) atTop (𝓝 slopeConstant) := by
  have lp : 0<slopeConstant := by unfold slopeConstant; positivity
  have shifts : Tendsto (fun c : ℝ => c-1) atTop atTop := by
    simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right atTop (-1:ℝ) tendsto_id
  have Ainf : Tendsto (fun c : ℝ => 4*π*((c-1)/24)) atTop atTop := by
    apply ((tendsto_atTop_add_const_right atTop (-1:ℝ) tendsto_id).atTop_mul_const (show 0<4*π/24 by positivity)).congr
    intro c; dsimp; ring
  have bound (ε : ℝ) (he : 0<ε) : ∀ᶠ c : ℝ in atTop,
      cuspGap (P c) c≠⊤ ∧ (cuspGap (P c) c).toReal/c≤1/slopeConstant+ε := by
    have lim := prescribed_band_limit.eventually_lt_const (show 1/slopeConstant<1/slopeConstant+ε by linarith)
    filter_upwards [lim,shifts.eventually bounds,Ainf.eventually cusp_large_scale,eventually_ge_atTop (49:ℝ)] with c u est scales hc
    let d := c-1
    let α := d/24
    have hd : 39≤d := by dsimp [d]; linarith
    have ha : 2≤α := by dsimp [α,d]; linarith
    obtain ⟨tail,band,vac⟩ := est
    have w : SpinlessFeasible α (seedThreshold d) (projectedSeed d) :=
      ⟨projected_seed_continuous hd,tail,fun _ hE => projected_seed_fourier_minus hd tail hE,vac,fun E _ hE => band E hE⟩
    have rule := spinless_cusp_lift (P c) ha scales.2.1 w
    have dp : 0<2*α+seedThreshold d := by unfold seedThreshold; nlinarith only [ha,mul_nonneg (by linarith : 0≤d) (sq_nonneg (spinSite d 0))]
    have ub : cuspGap (P c) c≤ENNReal.ofReal (2*α+seedThreshold d) := sInf_le ⟨_,⟨dp,rule⟩,rfl⟩
    have finite := (ub.trans_lt ENNReal.ofReal_lt_top).ne
    have b := (ENNReal.le_ofReal_iff_toReal_le finite dp.le).1 ub
    refine ⟨finite, (div_le_div_of_nonneg_right b (by linarith : (0:ℝ)≤c)).trans ?_⟩
    change ((c-1)/12+seedThreshold (c-1))/c<_ at u
    change (2*((c-1)/24)+seedThreshold (c-1))/c≤_
    rw [show 2*((c-1)/24)=(c-1)/12 by ring]
    exact u.le
  have ratio : Tendsto (fun c : ℝ => (cuspGap (P c) c).toReal/c) atTop (𝓝 (1/slopeConstant)) := by
    apply tendsto_order.2
    constructor
    · intro x hx
      filter_upwards [tested_lower_slope_limit.eventually_const_lt hx,bound 1 zero_lt_one,arithmetic_gap_lower_at_tested_period,period,eventually_ge_atTop (0:ℝ)] with c h b lower per hc
      have M := ENNReal.toReal_mono b.1 (lower (P c) per)
      have low (v : ℝ) : v≤(ENNReal.ofReal v).toReal := by rw [ENNReal.toReal_ofReal']; exact le_max_left _ _
      exact h.trans_le (div_le_div_of_nonneg_right ((low _).trans M) hc)
    · intro x hx
      filter_upwards [bound ((x-1/slopeConstant)/2) (by linarith)] with c h
      exact h.2.trans_lt (by linarith)
  simpa only [inv_div,one_div,inv_inv] using ratio.inv₀ (by positivity)


end ModularTwelve
