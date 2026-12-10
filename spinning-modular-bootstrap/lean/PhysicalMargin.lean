import WitnessDecay

namespace ModularTwelve
open MeasureTheory Real Set

/-- Any positive excess over the critical energy rate puts the radial lift in the physical strict weighted class. -/
theorem positive_excess_margin {α σ : ℝ} (hs : 0<σ) (ha : 0<α) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (tail : ∃ M : ℝ,0≤M ∧ ∀ E : ℝ,0≤E →
      |g E|≤M*exp (-(24*α*(2*π/3)+σ)*√(3*E/(24*α)))) :
    Integrable (fun p : ℝ × ℝ => |g (spinEnergy α p)| *
      exp ((4*π*α+σ/8)*(|p.1|+|p.2|))) := by
  obtain ⟨M,hM,h⟩ := tail
  let b := σ/8
  let A := 4*π*α
  have hb : 0<b := by dsimp [b]; positivity
  have i := ((exp_abs_integrable hb).mul_prod (exp_abs_integrable hb)).const_mul M
  apply i.mono' ((spin_energy_continuous ha.le hg).abs.mul (by fun_prop)).aestronglyMeasurable
  filter_upwards with p
  let x := √(3*spinEnergy α p/(24*α))
  let L := |p.1|+|p.2|
  have e0 : 0≤spinEnergy α p := by unfold spinEnergy; positivity
  have xs : x^2=(p.1^2+p.2^2)/8 := by
    rw [show x^2=3*spinEnergy α p/(24*α) from Real.sq_sqrt (by positivity)]
    unfold spinEnergy; field_simp; ring
  have le : L≤4*x := by
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (sqrt_nonneg _))
    dsimp only [L]; rw [mul_pow,xs]
    nlinarith only [sq_nonneg (|p.1|-|p.2|),sq_abs p.1,sq_abs p.2]
  have k : 0≤A+2*b := by dsimp [A,b]; positivity
  have ex : -(24*α*(2*π/3)+σ)*x+(A+b)*L ≤ -b*|p.1| + -b*|p.2| := by
    have H := mul_le_mul_of_nonneg_left le k
    dsimp only [A,b,L] at *
    linarith only [H]
  change ‖|g (spinEnergy α p)| *exp ((A+b)*L)‖ ≤ M*(exp (-b*|p.1|)*exp (-b*|p.2|))
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (exp_pos _).le)]
  apply (mul_le_mul_of_nonneg_right (h _ e0) (exp_pos _).le).trans
  rw [mul_assoc,←exp_add,←exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr ex) hM

end ModularTwelve

