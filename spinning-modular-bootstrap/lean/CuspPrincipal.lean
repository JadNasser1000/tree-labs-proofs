import CuspRadialBarrier

namespace ModularTwelve
open MeasureTheory Real Set

noncomputable def tailCoefficient := 2*(1+2/criticalSlit)/radialConstant

theorem tail_coefficient_pos : 0<tailCoefficient := by
  unfold tailCoefficient
  have hp := critical_slit_value.1
  have cp := radial_constant_pos
  positivity

/-- Transfer exterior domination by the constant character to an unweighted exponential tail. -/
theorem integrated_cusp_tail {α r K : ℝ} (ha : 2≤α) (hr : criticalSlit/2≤r)
    (k0 : 0≤K) {g f : ℝ → ℝ} (gc : Continuous g)
    (mi : IntegrableOn (principalMass α f) (Ioi r)) (dom : ∀ t∈Ioi r,|g t|≤K*|f t|) :
    let A := 4*π*α
    IntegrableOn (fun t => |g t| *exp (2*A*t)) (Ioi r) ∧
    (∫ t in Ioi r,|g t| *exp (2*A*t))≤K*tailCoefficient*√A*(∫ t in Ioi r,principalMass α f t) := by
  let A := 4*π*α
  have coef := tail_coefficient_pos
  have ap : 0<α := by linarith
  have Ap : 0<A := by dsimp [A]; positivity
  have major := mi.const_mul (K*tailCoefficient*√A)
  have eq (t : ℝ) (ht : t∈Ioi r) : |g t| *exp (2*A*t)≤K*tailCoefficient*√A*principalMass α f t := by
    have B := radial_vacuum_tail ha (hr.trans ht.le)
    change exp (2*A*t)≤tailCoefficient*√A*t*radialVacuum α t at B
    apply (mul_le_mul (dom t ht) B (exp_pos _).le (by positivity)).trans_eq
    unfold principalMass; ring
  have int := major.mono' ((gc.abs.mul (show Continuous (fun t : ℝ => exp (2*A*t)) by fun_prop)).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => by
      change ‖|g t| *exp (2*A*t)‖≤_
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (exp_pos _).le)]
      exact eq t ht))
  refine ⟨int,?_⟩
  have m := integral_mono_ae int major (ae_restrict_of_forall_mem measurableSet_Ioi eq)
  simpa only [integral_const_mul,Pi.mul_apply,A] using m

/-- The constant-character case at its original finite Cardy mass and the relaxed 2:1 mass ratio.
All inputs are real physical data and the real Hankel eigenrelation. -/
theorem principal_character_barrier {α r : ℝ} (ha : 2≤α) (large : 4*exp 2≤4*π*α)
    (hr : criticalSlit/2≤r) (hr1 : r<criticalSlit) {g : ℝ → ℝ} (gc : Continuous g)
    (mass : IntegrableOn (principalMass α g) (Ioi 0))
    (eig : ∀ t : ℝ,0≤t → radialHankel (4*π*α) g (t:ℂ)= -(g t:ℂ))
    (jp : 0<(∫ t in (0:ℝ)..r,principalMass α g t))
    (ratio : (∫ t in Ioi r,principalMass α g t)≤2*(∫ t in (0:ℝ)..r,principalMass α g t)) :
    let A := 4*π*α
    let l := (criticalSlit-r)/4
    A*lossConstant*(2*l)*√l≤log (196608*π*A^5)+log (1+2*tailCoefficient*√A/l)+1 := by
  let A := 4*π*α
  let J := ∫ t in (0:ℝ)..r,principalMass α g t
  let B := 98304*π*A^5
  let N := 2*tailCoefficient*√A
  have ap : 0<α := by linarith
  have Ap : 0<A := by dsimp [A]; positivity
  have A1 : 1≤A := by dsimp [A]; nlinarith only [mul_le_mul_of_nonneg_right Real.two_le_pi ap.le,ha]
  have b1 : 1≤B := by
    have u := one_le_pow₀ A1 (n:=5)
    dsimp only [B]; nlinarith only [mul_le_mul Real.two_le_pi u (by norm_num : (0:ℝ)≤1) pi_pos.le]
  have t0 := tail_coefficient_pos
  have n0 : 0≤N := by dsimp [N]; positivity
  have rp : 0≤r := (half_pos critical_slit_value.1).le.trans hr
  have rel (t : ℝ) (ht : 0≤t) : ‖radialHankel A g (t:ℂ)‖=|g t| := by
    rw [eig t ht,norm_neg,Complex.norm_real,Real.norm_eq_abs]
  obtain ⟨bi,bm⟩ := principal_total_bessel_mass ha large gc mass rel
  have ext := mass.mono_set (Ioi_subset_Ioi rp)
  have part := intervalIntegral.integral_interval_add_Ioi mass ext
  have M : (∫ t in Ioi (0:ℝ),principalMass α g t)≤3*J := by dsimp only [J]; linarith only [part,ratio]
  have supb : 2*A*(∫ t in Ioi (0:ℝ),besselMass A g t)≤B*J := by
    apply (mul_le_mul_of_nonneg_left bm (by positivity : 0≤2*A)).trans
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left M (by positivity : 0≤16384*π*A^4)) (by positivity : 0≤2*A)).trans_eq
    dsimp only [B]; ring
  have vc : Continuous (radialVacuum α) := by have := continuous_radial_i; unfold radialVacuum; fun_prop
  have upper (t : ℝ) (ht : t∈Icc 0 r) : radialVacuum α t≤2*exp (2*A*t) := by
    let u := √(1-1/α)
    let v := √(1-1/(2*α))
    have tp := ht.1
    have p : 0≤2*A*t := by positivity
    have u1 : u≤1 := Real.sqrt_le_one.mpr (by linarith [one_div_pos.mpr ap])
    have last := (radial_i_bounds (show 0≤2*A*t*u by dsimp [u]; positivity)).2.trans
      (exp_le_exp.mpr (mul_le_of_le_one_right p u1))
    have mid := (radial_i_bounds (show 0≤2*A*t*v by dsimp [v]; positivity)).1
    change radialI (2*A*t)-2*radialI (2*A*t*v)+radialI (2*A*t*u)≤_
    linarith only [(radial_i_bounds p).2,last,mid]
  obtain ⟨m,hm,peak⟩ := radial_interior_peak rp hr1.le gc vc upper
  obtain ⟨ti,tm⟩ := integrated_cusp_tail ha hr (K:=1) zero_le_one gc ext
    (fun t _ => show |g t|≤1*|g t| by rw [one_mul])
  have tail : (∫ t in Ioi r,|g t| *exp (2*A*t))≤N*J := by
    simp only [one_mul] at tm
    exact tm.trans ((mul_le_mul_of_nonneg_left ratio (by positivity : 0≤tailCoefficient*√A)).trans_eq (by dsimp [N,J]; ring))
  have R := (radial_mass_barrier Ap Ap.le hr hr1 hm jp b1 n0 gc.measurable bi rel peak supb ti tail).1 rfl
  simpa only [B,N,show 2*(98304*π*A^5)=196608*π*A^5 by ring] using R
end ModularTwelve
