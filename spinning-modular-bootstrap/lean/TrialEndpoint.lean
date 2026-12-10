import TrialVacuum
import UniversalEndpoint

namespace ModularTwelve.Cut
open Real Set Filter
open scoped Topology ENNReal

/-- At each requested accuracy the profile is fixed first, then works for every
sufficiently large real physical central charge. -/
theorem physical_radial_trials : AsymptoticRadialTrials := by
  intro ε he
  let f := fun t : ℝ => 1/12+(spinEdge+t)^2*(1+t)^2/(3*(1-t/rate)^2)
  have ct : ContinuousAt f 0 := by
    dsimp only [f]
    fun_prop (disch := norm_num)
  have edge : spinEdge^2/3=spinBandSlope := by unfold spinEdge criticalSlit spinBandSlope; ring
  have f0 : f 0=1/slopeConstant := by simpa [f,edge] using spin_band_coefficient
  have good := (ct.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))).eventually_lt_const
    (show f 0<1/slopeConstant+ε by rw [f0]; linarith)
  obtain ⟨t,ht,small⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0,t∈Ioo 0 rate from Ioo_mem_nhdsGT rate_pos).and good).exists
  let b := spinEdge+t
  let u := 1+t
  have be : spinEdge<b := by dsimp [b]; linarith only [ht.1]
  have bp := (show 0<spinEdge from half_pos critical_slit_value.1).trans be
  have uo : 1<u := by dsimp [u]; linarith only [ht.1]
  have up := zero_lt_one.trans uo
  obtain ⟨P,zb,hg⟩ := choose_profile be ht.1
  have rp := ratio_positive (hg.trans ht.2)
  have rp0 : 0<1-t/rate := sub_pos.mpr ((div_lt_one rate_pos).mpr ht.2)
  have rb : 1-t/rate≤P.ratio := sub_le_sub_left (div_le_div_of_nonneg_right hg.le rate_pos.le) 1
  let d := fun c : ℝ => (c-1)*u/P.ratio^2
  have di : Tendsto d atTop atTop := by
    apply ((tendsto_atTop_add_const_right atTop (-1:ℝ) tendsto_id).atTop_mul_const (div_pos up (sq_pos_of_pos rp))).congr
    intro c; dsimp [d]; ring
  have coeff : 1/12+b^2*u^2/(3*P.ratio^2)≤f t := by
    change 1/12+b^2*u^2/(3*P.ratio^2)≤1/12+b^2*u^2/(3*(1-t/rate)^2)
    apply add_le_add_right
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rp0.le rb 2) (by norm_num)
  filter_upwards [di.eventually (trial_physical_tails P uo rp),di.eventually (projected_band P zb uo),
    di.eventually (projected_vacuum_positive P uo rp),eventually_ge_atTop (49:ℝ)] with c tails band vac hc
  have cp : 0<c := by linarith
  have dp : 0<d c := by dsimp [d]; exact div_pos (mul_pos (by linarith) up) (sq_pos_of_pos rp)
  have D : target P u (d c)=c-1 := by dsimp [target,d]; field_simp
  have ap : 0<energyScale u (d c) := by unfold energyScale; positivity
  let T := energyScale u (d c)*b^2
  have proj := projected_trial_fourier (d:=target P u (d c)) (by rw [D]; linarith)
    (seed_continuous P u (d c)) tails.1 tails.2
  have phys : SpinlessFeasible (target P u (d c)/24) T (trial P u (d c)) := by
    refine ⟨proj.1,negative_projection_tail tails.1 tails.2,proj.2,vac,?_⟩
    intro E ep hE
    let x := √(E/energyScale u (d c))
    have bx : b≤x := Real.le_sqrt_of_sq_le ((le_div_iff₀ ap).mpr (by dsimp [T] at hE; linarith only [hE,mul_comm (energyScale u (d c)) (b^2)]))
    have eq : energyScale u (d c)*x^2=E := by
      dsimp only [x]; rw [sq_sqrt (div_nonneg ep ap.le)]; field_simp
    exact eq ▸ (band x bx).le
  rw [D] at phys
  let K := 1/12+b^2*u^2/(3*P.ratio^2)
  have Kp : 0<K := by dsimp [K]; positivity
  have gap : 2*((c-1)/24)+T=(c-1)*K := by dsimp [T,energyScale,d,K]; ring
  refine ⟨T,trial P u (d c),gap.symm ▸ mul_pos (by linarith) Kp,phys,?_⟩
  rw [gap]
  exact ((div_le_iff₀ cp).mpr (by nlinarith only [Kp] : (c-1)*K≤K*c)).trans (coeff.trans small.le)

end ModularTwelve.Cut

namespace ModularTwelve
open Real Filter
open scoped Topology ENNReal

/-- The exact reciprocal slope at the original continuous-spin infimum. -/
theorem original_continuous_spin_slope :
    Tendsto (fun c : ℝ => c/(continuousSpinGap c).toReal) atTop (𝓝 slopeConstant) :=
  continuous_spin_slope_of_attainment (radial_trials_upper Cut.physical_radial_trials)

/-- The original arithmetic slope whenever the period fits at the optimized gap. -/
theorem original_tested_arithmetic_slope (P : ℝ → CuspLattice)
    (period : ∀ᶠ c : ℝ in atTop,ENNReal.ofReal ((P c).L:ℝ)≤cuspGap (P c) c) :
    Tendsto (fun c : ℝ => c/(cuspGap (P c) c).toReal) atTop (𝓝 slopeConstant) := by
  apply cusp_slope_from_radial Cut.physical_radial_trials
  filter_upwards [arithmetic_gap_lower_at_tested_period,period] with c lower fits
  exact lower (P c) fits

/-- Both exact slopes on the full reduced rational grid, including growing cutoffs. -/
theorem original_logarithmic_cusp_slopes {ε : ℝ} (he : 0<ε) (Q : ℝ → ℕ)
    (depth : ∀ᶠ c : ℝ in atTop,(Q c:ℝ)≤(1-ε)*log c) :
    Tendsto (fun c : ℝ => c/(continuousSpinGap c).toReal) atTop (𝓝 slopeConstant) ∧
    Tendsto (fun c : ℝ => c/(cuspGap (fullRationalLattice (Q c)) c).toReal) atTop (𝓝 slopeConstant) := by
  refine ⟨original_continuous_spin_slope,cusp_slope_from_radial Cut.physical_radial_trials _ ?_⟩
  filter_upwards [arithmetic_gap_lower,logarithmic_period_window he,depth] with c lower fits bound
  exact lower _ (fits (Q c) bound)

theorem original_fixed_cusp_slope (Q : ℕ) :
    Tendsto (fun c : ℝ => c/(cuspGap (fullRationalLattice Q) c).toReal) atTop (𝓝 slopeConstant) := by
  apply cusp_slope_from_radial Cut.physical_radial_trials
  filter_upwards [arithmetic_gap_lower,eventually_ge_atTop (12*(Nat.lcmUpto Q:ℝ)+1)] with c lower hc
  apply lower
  change (Nat.lcmUpto Q:ℝ)≤_
  linarith

/-- Direct bound on any feasible test gap covering its whole residue period, with
an onset uniform in the lattice. This also applies before taking the infimum. -/
theorem original_tested_gap_lower : ∀ᶠ c : ℝ in atTop,∀ (P : CuspLattice) (Δ : ℝ),
    0<Δ → (P.L:ℝ)≤Δ → CuspFeasible P ((c-1)/24) Δ →
    (c-1)/slopeConstant-cuspGapCoefficient*c^(1/3:ℝ)*(log c)^(2/3:ℝ)≤Δ := by
  have Ainf : Tendsto (fun c : ℝ => 4*π*((c-1)/24)) atTop atTop := by
    have inf := (tendsto_atTop_add_const_right atTop (-1:ℝ) tendsto_id).atTop_mul_const (show 0<4*π/24 by positivity)
    apply inf.congr
    intro c
    dsimp; ring
  filter_upwards [Ainf.eventually cusp_large_scale,eventually_ge_atTop (2401:ℝ)] with c largeScale hc
  intro P Δ hΔ periodAtTest test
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
  have h := cusp_feasible_gap_bound P ha hΔ largeScale (Or.inl periodAtTest) test
  rw [leading]
  change 2*α*(1+criticalSlit^2)-cuspGapCoefficient*α*(log A/A)^(2/3:ℝ)≤Δ at h
  linarith only [h,mul_le_mul_of_nonneg_left scale k0]

theorem slope_constant_arsinh : slopeConstant=12*π^2/(π^2+4*(arsinh 1)^2) := by
  norm_num [slopeConstant,arsinh]

/-- Quantitative bound and exact slope in the manuscript's continuous-spin theorem. -/
theorem main_CS :
    (∃ c₀ C : ℝ,49≤c₀ ∧ 0<C ∧ ∀ c : ℝ,c₀≤c →
      ENNReal.ofReal ((c-1)/slopeConstant-C*c^(1/3:ℝ)*(log c)^(2/3:ℝ))≤continuousSpinGap c) ∧
    Tendsto (fun c : ℝ => c/(continuousSpinGap c).toReal) atTop (𝓝 slopeConstant) :=
  ⟨continuous_spin_lower_theorem,original_continuous_spin_slope⟩

/-- Uniform quantitative bound on all reduced rationals and the matching limiting slope. -/
theorem allcusp {ε : ℝ} (he : 0<ε) :
    (∀ᶠ c : ℝ in atTop,∀ Q : ℕ,1≤Q → (Q:ℝ)≤(1-ε)*log c →
      ENNReal.ofReal ((c-1)/slopeConstant-cuspGapCoefficient*c^(1/3:ℝ)*(log (Q*c))^(2/3:ℝ))
        ≤cuspGap (fullRationalLattice Q) c) ∧
    (∀ Q : ℝ → ℕ,(∀ᶠ c : ℝ in atTop,(Q c:ℝ)≤(1-ε)*log c) →
      Tendsto (fun c : ℝ => c/(cuspGap (fullRationalLattice (Q c)) c).toReal) atTop (𝓝 slopeConstant)) :=
  ⟨full_rational_gap_lower he,fun Q depth => (original_logarithmic_cusp_slopes he Q depth).2⟩

end ModularTwelve
