import ContinuousGap
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace ModularTwelve
open Real Filter Set
open scoped Topology ENNReal

/-- The exact witness obligation on the upper-bound side, in the same functional class
and physical coordinates used to define the optimized continuous-spin gap. -/
def UpperAttainment : Prop := ∀ ε : ℝ, 0<ε → ∀ᶠ c : ℝ in atTop,
  ∃ f, Admissible ((c-1)/24) f ∧ rulesOut ((c-1)/24) ((1/slopeConstant+ε)*c) f

private theorem lower_slope_limit :
    Tendsto (fun c : ℝ => ((c-1)/slopeConstant-gapCoefficient*c^(1/3:ℝ)*(log c)^(2/3:ℝ))/c)
      atTop (𝓝 (1/slopeConstant)) := by
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have a : Tendsto (fun c : ℝ => (log c/c)^(2/3:ℝ)) atTop (𝓝 0) := by
    simpa only [id_eq,Real.zero_rpow (by norm_num : (2/3:ℝ)≠0)] using h.rpow_const (Or.inr (by norm_num : (0:ℝ)≤2/3))
  have b : Tendsto (fun c : ℝ => (1-c⁻¹)/slopeConstant-gapCoefficient*(log c/c)^(2/3:ℝ)) atTop (𝓝 (1/slopeConstant)) := by
    simpa using (((tendsto_const_nhds (x:=(1:ℝ))).sub tendsto_inv_atTop_zero).div_const slopeConstant).sub (a.const_mul gapCoefficient)
  apply b.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with c hc
  have cp : 0<c := zero_lt_one.trans hc
  have eq : c^(1/3:ℝ)*c^(2/3:ℝ)=c := by rw [←Real.rpow_add cp]; norm_num
  have nn : c^(2/3:ℝ)≠0 := (Real.rpow_pos_of_pos cp _).ne'
  have sp : slopeConstant≠0 := by unfold slopeConstant; positivity
  rw [Real.div_rpow (log_nonneg hc.le) cp.le]
  field_simp [cp.ne',nn,sp]
  linear_combination (norm:=ring_nf) gapCoefficient*(log c)^(2/3:ℝ)*slopeConstant*eq

theorem continuous_spin_slope_of_attainment (upper : UpperAttainment) :
    Tendsto (fun c : ℝ => c/(continuousSpinGap c).toReal) atTop (𝓝 slopeConstant) := by
  have lp : 0<slopeConstant := by unfold slopeConstant; positivity
  have bound (ε : ℝ) (he : 0<ε) : ∀ᶠ c : ℝ in atTop,
      continuousSpinGap c≠⊤ ∧ (continuousSpinGap c).toReal/c≤1/slopeConstant+ε := by
    filter_upwards [upper ε he,eventually_gt_atTop (0:ℝ)] with c h hc
    obtain ⟨f,had,rule⟩ := h
    let Δ := (1/slopeConstant+ε)*c
    have dp : 0<Δ := by dsimp [Δ]; positivity
    have ub : continuousSpinGap c≤ENNReal.ofReal Δ := sInf_le ⟨Δ,⟨dp,f,had,rule⟩,rfl⟩
    have finite := (ub.trans_lt ENNReal.ofReal_lt_top).ne
    exact ⟨finite,(div_le_iff₀ hc).2 ((ENNReal.le_ofReal_iff_toReal_le finite dp.le).1 ub)⟩
  have ratio : Tendsto (fun c : ℝ => (continuousSpinGap c).toReal/c) atTop (𝓝 (1/slopeConstant)) := by
    apply tendsto_order.2
    constructor
    · intro x hx
      filter_upwards [lower_slope_limit.eventually_const_lt hx,bound 1 zero_lt_one,eventually_ge_atTop (2401:ℝ)] with c h b hc
      have M := ENNReal.toReal_mono b.1 (continuous_spin_gap_lower hc)
      have low (v : ℝ) : v≤(ENNReal.ofReal v).toReal := by rw [ENNReal.toReal_ofReal']; exact le_max_left _ _
      exact h.trans_le (div_le_div_of_nonneg_right ((low _).trans M) (by linarith))
    · intro x hx
      filter_upwards [bound ((x-1/slopeConstant)/2) (by linarith)] with c h
      exact h.2.trans_lt (by linarith)
  simpa only [inv_div,one_div,inv_inv] using ratio.inv₀ (by positivity)

end ModularTwelve
