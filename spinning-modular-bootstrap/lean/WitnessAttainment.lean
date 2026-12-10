import WitnessVacuum
import Slope

namespace ModularTwelve
open MeasureTheory Real Set Filter
open scoped Topology

/-- The one-dimensional hypotheses for the explicit spinless functional at a band threshold T.
All transforms and vacuum weights are integrals in the physical energy coordinate. -/
structure SpinlessFeasible (α T : ℝ) (g : ℝ → ℝ) : Prop where
  continuous : ContinuousOn g (Ici 0)
  tail : SpinlessTail α g
  fourier_minus : ∀ E : ℝ,0≤E → spinTransform g E = -g E
  vacuum : 0 < -(2*π)*(∫ E in Ioi (0:ℝ),g E*spinVacWeight α E)
  band : ∀ E : ℝ,0≤E → T≤E → 0≤g E

/-- Direct transfer at the same gap, with no smoothing, threshold loss or vacuum rescaling. -/
theorem spinless_lift_feasible {α T : ℝ} (ha : 2≤α) {g : ℝ → ℝ} (w : SpinlessFeasible α T g) :
    Admissible α (fun p => g (spinEnergy α p)) ∧
      rulesOut α (2*α+T) (fun p => g (spinEnergy α p)) := by
  have ap : 0<α := by linarith
  have ep (p : ℝ × ℝ) : 0≤spinEnergy α p := by dsimp [spinEnergy]; positivity
  constructor
  · refine ⟨ha,?_,?_,⟨π/8,by positivity,spin_quadrant_margin ap w.continuous w.tail⟩,?_,?_⟩
    · intro x y; simp [spinEnergy]
    · intro p; simp [spinEnergy,add_comm]
    · intro p
      rw [spin_fourier_transfer ap w.continuous w.tail,w.fourier_minus _ (ep p),neg_neg]
    · rw [spin_vacuum_transfer ha w.continuous w.tail]; exact w.vacuum
  · intro p hp
    apply w.band _ (ep p)
    dsimp only [spinEnergy]
    linarith only [hp]

/-- The exact energy coefficient ξ*₁ in the spinless Theorem 5. -/
noncomputable def spinBandSlope := (log (1+√2)/π)^2/3

/-- The part of the one-dimensional construction sufficient for the slope. The O(c'^(1/3))
includes the source threshold's additive one. This proposition is an explicit input. -/
def SpinlessConstruction : Prop :=
  ∃ B : ℝ,0<B ∧ ∀ᶠ c : ℝ in atTop,∃ (T : ℝ) (g : ℝ → ℝ),
    SpinlessFeasible ((c-1)/24) T g ∧ T≤spinBandSlope*(c-1)+B*(c-1)^(1/3:ℝ)+1

theorem spin_band_coefficient : 1/12+spinBandSlope=1/slopeConstant := by
  unfold spinBandSlope slopeConstant
  have d : π^2+4*(log (1+√2))^2≠0 := by positivity
  field_simp
  ring

theorem upper_attainment_of_spinless (h : SpinlessConstruction) : UpperAttainment := by
  obtain ⟨B,bp,hw⟩ := h
  intro ε he
  have lim : Tendsto (fun c : ℝ => B*c^(-(2/3:ℝ))+c⁻¹) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2/3)).const_mul B).add tendsto_inv_atTop_zero
  filter_upwards [hw,lim.eventually_lt_const he,eventually_ge_atTop (49:ℝ)] with c hT small hc
  obtain ⟨T,g,w,band⟩ := hT
  have cp : 0<c := by linarith
  have a : 2≤(c-1)/24 := by linarith
  obtain ⟨ad,feas⟩ := spinless_lift_feasible a w
  refine ⟨_,ad,fun p hp => feas p (le_trans ?_ hp)⟩
  have bn := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith : 0≤c-1)
    (sub_le_self c zero_le_one) (by norm_num : (0:ℝ)≤1/3)) bp.le
  have fact : c^(-(2/3:ℝ))*c=c^(1/3:ℝ) := by
    calc
      _=c^(-(2/3:ℝ))*c^(1:ℝ) := by rw [Real.rpow_one]
      _=_ := by rw [←Real.rpow_add cp]; norm_num
  have loss := mul_lt_mul_of_pos_right small cp
  change (B*c^(-(2/3:ℝ))+c⁻¹)*c<ε*c at loss
  rw [add_mul,mul_assoc,fact,inv_mul_cancel₀ cp.ne'] at loss
  have s : 0≤1/slopeConstant := by unfold slopeConstant; positivity
  rw [←spin_band_coefficient] at s ⊢
  linarith only [band,bn,loss,s]

/-- The full continuous-spin limit relative only to the one-dimensional witness construction. -/
theorem continuous_spin_slope_of_spinless (h : SpinlessConstruction) :
    Tendsto (fun c : ℝ => c/(continuousSpinGap c).toReal) atTop (𝓝 slopeConstant) :=
  continuous_spin_slope_of_attainment (upper_attainment_of_spinless h)

end ModularTwelve
