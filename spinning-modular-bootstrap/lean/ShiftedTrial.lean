import RealEnvelope
import HankelProjection

namespace ModularTwelve
open Real MeasureTheory Filter Set
open scoped Topology

/-- Evaluating the witness from charge D+4 in the class for D buys the full
physical tail margin π, already from the critical Hankel estimate. -/
theorem shifted_rate_comparison {D E : ℝ} (hd : 48≤D) (he : 0≤E) :
    (D*(2*π/3)+π)*√(3*E/D)≤((D+4)*(2*π/3))*√(3*E/(D+4)) := by
  have dp : 0<D := by linarith only [hd]
  have gp : 0<D+4 := by positivity
  have sp := sqrt_pos.mpr dp
  have sg := sqrt_pos.mpr gp
  have k : (2*D+3)*√(D+4)≤(2*(D+4))*√D := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt gp.le,sq_sqrt dp.le]
    have b : 0≤(D+4)*(4*D-9) := mul_nonneg gp.le (by linarith only [hd])
    linarith only [b,show (2*(D+4))^2*D-(2*D+3)^2*(D+4)=(D+4)*(4*D-9) by ring]
  have v := (div_le_div_iff₀ sp sg).mpr k
  have h := mul_le_mul_of_nonneg_left v (show 0≤π*√(3*E)/3 by positivity)
  rw [sqrt_div (by positivity),sqrt_div (by positivity)]
  convert h using 1 <;> ring

theorem shifted_return_tail {D : ℝ} (hd : 48≤D) :
    SpinlessTail (D/24) (spinTransform (spinSeed (D+4))) := by
  have gp : 0<D+4 := by linarith only [hd]
  have lg : 39≤D+4 := by linarith only [hd]
  let M := 2*(D+4)/3*transformTailConstant
  refine ⟨max M 0,le_max_right _ _,?_⟩
  intro E he
  let x := √(3*E/(D+4))
  have en : (D+4)*x^2/3=E := by dsimp [x]; rw [sq_sqrt (by positivity)]; field_simp
  have b := seed_hankel_critical_decay lg (sqrt_nonneg (3*E/(D+4)))
  change |spinTransform (spinSeed (D+4)) ((D+4)*x^2/3)|≤M*exp (-(2*π*(D+4)/3)*x) at b
  rw [en] at b
  rw [show 24*(D/24)=D by ring]
  apply b.trans (mul_le_mul (le_max_left _ _) (exp_le_exp.mpr ?_) (exp_pos _).le (le_max_right _ _))
  dsimp only [x]; linarith only [shifted_rate_comparison hd he]

theorem shifted_real_tail {D : ℝ} (hd : 48≤D) : SpinlessTail (D/24) (spinSeed (D+4)) := by
  obtain ⟨A,a,H⟩ := real_seed_critical_tail (by linarith only [hd] : 39≤D+4)
  refine ⟨A,a,?_⟩
  intro E he
  have I := H E he
  rw [show 24*((D+4)/24)=D+4 by ring] at I
  rw [show 24*(D/24)=D by ring]
  apply I.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) a)
  have v := shifted_rate_comparison hd he
  have w := mul_nonneg pi_pos.le (sqrt_nonneg (3*E/(D+4)))
  linarith only [v,w]

theorem shifted_projected_tail {D : ℝ} (hd : 48≤D) : SpinlessTail (D/24) (projectedSeed (D+4)) := by
  obtain ⟨A,a,H⟩ := shifted_real_tail hd
  obtain ⟨B,b,K⟩ := shifted_return_tail hd
  refine ⟨(A+B)/2,by positivity,?_⟩
  intro E he
  have h := H E he
  have J := K E he
  unfold projectedSeed
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have N : |spinSeed (D+4) E-spinTransform (spinSeed (D+4)) E|≤
      |spinSeed (D+4) E|+|spinTransform (spinSeed (D+4)) E| := by
    simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (spinSeed (D+4) E) (-(spinTransform (spinSeed (D+4)) E))
  linarith only [N,h,J]

/-- The remaining signed hypotheses use the actual vacuum charge D/24.
The two charges are distinguished throughout. -/
def ShiftedSigns : Prop := ∀ᶠ D : ℝ in atTop,
  (∀ E : ℝ,seedThreshold (D+4)≤E → 0≤projectedSeed (D+4) E) ∧
  0 < -(2*π)*(∫ E in Ioi (0:ℝ),projectedSeed (D+4) E*spinVacWeight (D/24) E)

theorem shifted_trial_feasible (h : ShiftedSigns) :
    ∀ᶠ D : ℝ in atTop,SpinlessFeasible (D/24) (seedThreshold (D+4)) (projectedSeed (D+4)) := by
  filter_upwards [h,eventually_ge_atTop (48:ℝ)] with D signs hd
  have lg : 39≤D+4 := by linarith only [hd]
  exact ⟨projected_seed_continuous lg,shifted_projected_tail hd,fun _ he => prescribed_projection_eigenvalue lg he,
    signs.2,fun E _ en => signs.1 E en⟩

end ModularTwelve
