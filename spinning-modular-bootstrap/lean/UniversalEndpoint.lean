import OriginalScope

namespace ModularTwelve
open Real Set Filter
open scoped Topology ENNReal

/-- An admissible radial trial at each sufficiently large physical charge for each accuracy. -/
def AsymptoticRadialTrials : Prop := ∀ ε : ℝ,0<ε → ∀ᶠ c : ℝ in atTop,
    ∃ (T : ℝ) (g : ℝ → ℝ),0<2*((c-1)/24)+T ∧ SpinlessFeasible ((c-1)/24) T g ∧
    (2*((c-1)/24)+T)/c≤1/slopeConstant+ε

theorem radial_trials_upper (trials : AsymptoticRadialTrials) : UpperAttainment := by
  intro ε he
  filter_upwards [trials ε he,eventually_ge_atTop (49:ℝ)] with c witness hc
  obtain ⟨T,g,_,feas,bound⟩ := witness
  obtain ⟨ad,rule⟩ := spinless_lift_feasible (by linarith : 2≤(c-1)/24) feas
  refine ⟨_,ad,fun p hp => rule p (le_trans ?_ hp)⟩
  exact (div_le_iff₀ (by linarith : 0<c)).mp bound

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

/-- A single family of radial trials gives a uniform upper bound for every cusp lattice. -/
theorem cusp_slope_from_radial (trials : AsymptoticRadialTrials) (P : ℝ → CuspLattice)
    (low : ∀ᶠ c : ℝ in atTop, ENNReal.ofReal ((c-1)/slopeConstant-
        cuspGapCoefficient*c^(1/3:ℝ)*(log c)^(2/3:ℝ))≤cuspGap (P c) c) :
    Tendsto (fun c : ℝ => c/(cuspGap (P c) c).toReal) atTop (𝓝 slopeConstant) := by
  have Ainf : Tendsto (fun c : ℝ => 4*π*((c-1)/24)) atTop atTop := by
    apply ((tendsto_atTop_add_const_right atTop (-1:ℝ) tendsto_id).atTop_mul_const (show 0<4*π/24 by positivity)).congr
    intro c; dsimp; ring
  have bound (ε : ℝ) (he : 0<ε) : ∀ᶠ c : ℝ in atTop,
      cuspGap (P c) c≠⊤ ∧ (cuspGap (P c) c).toReal/c≤1/slopeConstant+ε := by
    filter_upwards [trials ε he,Ainf.eventually cusp_large_scale,eventually_ge_atTop (49:ℝ)] with c witness scales hc
    obtain ⟨T,g,dp,feas,ratio⟩ := witness
    have rule := spinless_cusp_lift (P c) (by linarith : 2≤(c-1)/24) scales.2.1 feas
    have ub : cuspGap (P c) c≤ENNReal.ofReal (2*((c-1)/24)+T) := sInf_le ⟨_,⟨dp,rule⟩,rfl⟩
    have finite := (ub.trans_lt ENNReal.ofReal_lt_top).ne
    have b := (ENNReal.le_ofReal_iff_toReal_le finite dp.le).1 ub
    exact ⟨finite,(div_le_div_of_nonneg_right b (by linarith : (0:ℝ)≤c)).trans ratio⟩
  have ratio : Tendsto (fun c : ℝ => (cuspGap (P c) c).toReal/c) atTop (𝓝 (1/slopeConstant)) := by
    apply tendsto_order.2
    constructor
    · intro x hx
      filter_upwards [tested_lower_slope_limit.eventually_const_lt hx,bound 1 zero_lt_one,low,eventually_ge_atTop (0:ℝ)] with c h b lower hc
      have M := ENNReal.toReal_mono b.1 lower
      have lift (v : ℝ) : v≤(ENNReal.ofReal v).toReal := by rw [ENNReal.toReal_ofReal']; exact le_max_left _ _
      exact h.trans_le (div_le_div_of_nonneg_right ((lift _).trans M) hc)
    · intro x hx
      filter_upwards [bound ((x-1/slopeConstant)/2) (by linarith)] with c h
      exact h.2.trans_lt (by linarith)
  simpa only [inv_div,one_div,inv_inv] using ratio.inv₀ (by unfold slopeConstant; positivity)

end ModularTwelve
