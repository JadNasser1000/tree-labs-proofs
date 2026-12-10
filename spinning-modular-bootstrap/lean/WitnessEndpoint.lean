import WitnessProjection

namespace ModularTwelve
open Real MeasureTheory Set Filter
open scoped Topology

/-- The prescribed first quantile alone fixes the asymptotic physical trial gap. -/
theorem prescribed_band_limit :
    Tendsto (fun c : ℝ => ((c-1)/12+seedThreshold (c-1))/c) atTop (𝓝 (1/slopeConstant)) := by
  have site := spin_first_site_limit.comp (tendsto_atTop_add_const_right atTop (-1:ℝ) tendsto_id)
  change Tendsto _ _ _ at site
  have S : Tendsto (fun c : ℝ => spinSite (c-1) 0) atTop (𝓝 spinEdge) := by
    simpa [Function.comp_def,sub_eq_add_neg] using site
  have lim := ((tendsto_const_nhds (x:=(1:ℝ))).sub tendsto_inv_atTop_zero).mul
    ((tendsto_const_nhds (x:=(1/12:ℝ))).add ((S.pow 2).div_const 3))
  have edge : spinEdge^2/3=spinBandSlope := by unfold spinEdge criticalSlit spinBandSlope; ring
  have L := lim.add tendsto_inv_atTop_zero
  rw [sub_zero,one_mul,edge,spin_band_coefficient,add_zero] at L
  apply L.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with c hc
  change (1-c⁻¹)*(1/12+(spinSite (c-1) 0)^2/3)+c⁻¹=_
  unfold seedThreshold; field_simp; ring

/-- Precisely the outstanding estimates on one explicit function; no existential
witness, slope, eigenfunction identity or normalization is included in this proposition. -/
def ProjectedEstimates : Prop := ∀ᶠ d : ℝ in atTop,
  SpinlessTail (d/24) (projectedSeed d) ∧
  (∀ E : ℝ,seedThreshold d≤E → 0≤projectedSeed d E) ∧
  0 < -(2*π)*(∫ E in Ioi (0:ℝ),projectedSeed d E*spinVacWeight (d/24) E)

/-- Exact 2D attainment follows from the three analytical estimates on the prescribed product. -/
theorem upper_attainment_of_projected_estimates (bounds : ProjectedEstimates) : UpperAttainment := by
  intro ε he
  have shifts : Tendsto (fun c : ℝ => c-1) atTop atTop := by
    simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right atTop (-1:ℝ) tendsto_id
  have ratio := prescribed_band_limit.eventually_lt_const (show 1/slopeConstant<1/slopeConstant+ε by linarith)
  filter_upwards [shifts.eventually bounds,ratio,eventually_ge_atTop (49:ℝ)] with c h u hc
  let d := c-1
  have hd : 39≤d := by dsimp [d]; linarith
  have ha : 2≤d/24 := by dsimp [d]; linarith
  obtain ⟨tail,band,vac⟩ := h
  have w : SpinlessFeasible (d/24) (seedThreshold d) (projectedSeed d) :=
    ⟨projected_seed_continuous hd,tail,fun _ hE => projected_seed_fourier_minus hd tail hE,vac,
     fun E _ hE => band E hE⟩
  obtain ⟨ad,rule⟩ := spinless_lift_feasible ha w
  refine ⟨_,ad,fun p hp => rule p (le_trans ?_ hp)⟩
  change ((c-1)/12+seedThreshold (c-1))/c<_ at u
  have b := (div_lt_iff₀ (show 0<c by linarith)).mp u
  dsimp only [d]
  linarith only [b]

theorem continuous_spin_slope_of_projected_estimates (bounds : ProjectedEstimates) :
    Tendsto (fun c : ℝ => c/(continuousSpinGap c).toReal) atTop (𝓝 slopeConstant) :=
  continuous_spin_slope_of_attainment (upper_attainment_of_projected_estimates bounds)

end ModularTwelve
