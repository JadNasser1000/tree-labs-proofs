import RadialVacuum

namespace ModularTwelve
open Real

/-- All nontrivial cusp Bessel weights are exponentially dominated by the true
spinless vacuum on the whole physical exterior, uniformly in the denominator. -/
theorem cusp_weight_suppression {α t q : ℝ} (ha : 2≤α) (ht : criticalSlit/2≤t) (hq : 2≤q) :
    let A := 4*π*α
    radialI (2*(A/q)*t) ≤ exp (-(A*criticalSlit/4))/radialConstant*radialVacuum α t := by
  let A := 4*π*α
  let x := A*t
  have tp := critical_slit_value.1
  have tc : 0≤t := by linarith
  have Ap : 0<A := by dsimp [A]; positivity
  have x0 : 0≤x := mul_nonneg Ap.le tc
  have sp : 0<√(1+x) := sqrt_pos.2 (by linarith)
  have cv := radial_constant_pos
  have ve := radial_vacuum_exterior ha ht
  change radialConstant*exp (2*A*t)/√(1+x)≤radialVacuum α t at ve
  rw [mul_assoc 2 A t] at ve
  have q0 : 0<q := by linarith
  have harg : 2*(A/q)*t≤x := by
    change _ ≤ A*t
    refine mul_le_mul_of_nonneg_right ?_ tc
    rw [mul_div_assoc',div_le_iff₀ q0]
    nlinarith only [mul_le_mul_of_nonneg_left hq Ap.le]
  have iup := (radial_i_bounds (show 0≤2*(A/q)*t by positivity)).2.trans (Real.exp_le_exp.2 harg)
  have ss : √(1+x)≤exp (x/2) := by
    rw [←Real.sqrt_sq (exp_pos (x/2)).le,←Real.exp_nat_mul]
    exact Real.sqrt_le_sqrt (by simpa only [Nat.cast_ofNat,show 2*(x/2)=x by ring,add_comm] using Real.add_one_le_exp x)
  have one : radialConstant*exp (3*x/2) ≤ radialVacuum α t := by
    apply le_trans _ ve
    apply (le_div_iff₀ sp).2
    apply (mul_le_mul_of_nonneg_left ss (by positivity : 0≤radialConstant*exp (3*x/2))).trans_eq
    rw [mul_assoc,←exp_add,show 3*x/2+x/2=2*x by ring]
  have bound : A*criticalSlit/4≤x/2 := by dsimp [x]; nlinarith only [mul_le_mul_of_nonneg_left ht Ap.le]
  change _ ≤ exp (-(A*criticalSlit/4))/radialConstant*radialVacuum α t
  apply iup.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left one (by positivity : 0≤exp (-(A*criticalSlit/4))/radialConstant))
  rw [show exp (-(A*criticalSlit/4))/radialConstant*(radialConstant*exp (3*x/2)) =
      exp (-(A*criticalSlit/4))*exp (3*x/2) by field_simp,←Real.exp_add]
  exact exp_le_exp.2 (by linarith)

theorem radial_vacuum_tail {α t : ℝ} (ha : 2≤α) (ht : criticalSlit/2≤t) :
    let A := 4*π*α
    exp (2*A*t) ≤ (2*(1+2/criticalSlit)/radialConstant)*√A*t*radialVacuum α t := by
  let A := 4*π*α
  have tp := critical_slit_value.1
  have tc : 0≤t := by linarith
  have A1 : 1≤A := by dsimp [A]; nlinarith only [mul_le_mul_of_nonneg_right Real.two_le_pi (show 0≤α by linarith),ha]
  have a0 : 0≤A := zero_le_one.trans A1
  have sa := Real.sq_sqrt a0
  have ss : 0<√(1+A*t) := sqrt_pos.2 (by linarith only [mul_nonneg a0 tc])
  have den : √(1+A*t)≤2*√A*(1+t) := by
    apply Real.sqrt_le_iff.2 ⟨by positivity,?_⟩
    nlinarith only [sa,A1,mul_nonneg a0 tc,mul_nonneg a0 (sq_nonneg t),
      congrArg (fun u : ℝ => u*t) sa,congrArg (fun u : ℝ => u*t^2) sa]
  have small : 1+t≤(1+2/criticalSlit)*t := by
    have hh : 1≤2/criticalSlit*t := by
      rw [div_mul_eq_mul_div,le_div_iff₀ tp]; linarith
    linarith only [hh,show (1+2/criticalSlit)*t=t+2/criticalSlit*t by ring]
  have ve := (div_le_iff₀ ss).1 (radial_vacuum_exterior ha ht)
  have vp : 0≤radialVacuum α t := by
    apply (show 0≤radialConstant*exp (2*A*t)/√(1+A*t) by have := radial_constant_pos; positivity).trans (radial_vacuum_exterior ha ht)
  have dp := den.trans (mul_le_mul_of_nonneg_left small (by positivity))
  have H := ve.trans (mul_le_mul_of_nonneg_left dp vp)
  change exp (2*A*t) ≤ _
  apply le_of_mul_le_mul_left (a:=radialConstant) _ radial_constant_pos
  convert H using 1; dsimp only [A]; field_simp [radial_constant_pos.ne']

end ModularTwelve
