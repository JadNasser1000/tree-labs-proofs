import AngularKernels
import CuspLoss

namespace ModularTwelve
open Real MeasureTheory Set

private noncomputable def hyperbolicPair (u v θ : ℝ) :=
  cosh (u*(cos θ-sin θ))*cosh (v*(cos θ+sin θ))

private theorem pair_mean (u v : ℝ) :
    (∫ θ in (0:ℝ)..2*π,hyperbolicPair u v θ)/(2*π)=radialI (√(2*(u^2+v^2))) := by
  let G := fun (θ : ℝ) => cosh ((√2*u)*cos θ)*cosh ((√2*v)*sin θ)
  have per : Function.Periodic G (2*π) := fun θ => by simp [G]
  have ss := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have eq (θ : ℝ) : hyperbolicPair u v θ=G (θ+π/4) := by
    dsimp [G,hyperbolicPair]
    rw [cos_add,sin_add,Real.cos_pi_div_four,Real.sin_pi_div_four]
    congr 2 <;> nlinarith only [ss,congrArg (fun x : ℝ => x*u*cos θ) ss,
      congrArg (fun x : ℝ => x*u*sin θ) ss,congrArg (fun x : ℝ => x*v*cos θ) ss,
      congrArg (fun x : ℝ => x*v*sin θ) ss]
  simp_rw [eq]
  rw [intervalIntegral.integral_comp_add_right]
  simp only [zero_add]
  rw [add_comm (2*π),per.intervalIntegral_add_eq (π/4) 0,zero_add]
  change (∫ θ in (0:ℝ)..2*π,cosh ((√2*u)*cos θ)*cosh ((√2*v)*sin θ))/(2*π)=_
  rw [angular_chiral_product]
  congr 2; rw [mul_pow,mul_pow,ss]; ring

noncomputable def radialVacuum (α t : ℝ) :=
  let A := 4*π*α
  radialI (2*A*t)-2*radialI (2*A*t*√(1-1/(2*α)))+radialI (2*A*t*√(1-1/α))

/-- Identification with the physical radial vacuum, including both descendant shifts. -/
theorem radial_vacuum_angular {α t : ℝ} (ha : 2≤α) (ht : 0≤t) :
    let A := 4*π*α
    let k := A*(1-√(1-1/α))
    radialVacuum α t=(∫ θ in (0:ℝ)..2*π,angular A k t θ)/(2*π) := by
  let A := 4*π*α
  let v := √(1-1/α)
  let k := A*(1-v)
  let R := A*t
  let r := R*v
  have ap : 0<α := by linarith
  have Rp : 0≤R := by dsimp [R,A]; positivity
  have rp : 0≤r := by dsimp [r,v]; positivity
  have vs : v^2=1-1/α := Real.sq_sqrt (sub_nonneg.mpr ((div_le_one ap).2 (by linarith)))
  have asq := Real.sq_sqrt (show 0≤1-1/(2*α) by
    rw [sub_nonneg,div_le_one (by positivity)]; linarith)
  have self (x : ℝ) (hx : 0≤x) : √(2*(x^2+x^2))=2*x := by
    rw [show 2*(x^2+x^2)=(2*x)^2 by ring,Real.sqrt_sq (by positivity)]
  have mid : √(2*(R^2+r^2))=2*R*√(1-1/(2*α)) := by
    have e : 2*(R^2+r^2)=(2*R*√(1-1/(2*α)))^2 := by
      dsimp [r]
      rw [mul_pow R v,mul_pow (2*R) _,asq,vs]; ring
    rw [e,Real.sqrt_sq (by positivity)]
  have eq (θ : ℝ) : angular A k t θ=hyperbolicPair R R θ-hyperbolicPair r R θ-
      hyperbolicPair R r θ+hyperbolicPair r r θ := by
    have h : (A-k)*t=r := by dsimp [r,R,k]; ring
    simp only [angular,chiral,hyperbolicPair,←mul_assoc,h,R]
    ring
  have ii (a b : ℝ) := (show Continuous (hyperbolicPair a b) by unfold hyperbolicPair; fun_prop).intervalIntegrable (μ:=volume) 0 (2*π)
  have hh (a b : ℝ) := (div_eq_iff (show 2*π≠0 by positivity)).1 (pair_mean a b)
  change radialVacuum α t=(∫ θ in (0:ℝ)..2*π,angular A k t θ)/(2*π)
  simp_rw [eq]
  rw [intervalIntegral.integral_add (((ii R R).sub (ii r R)).sub (ii R r)) (ii r r),
    intervalIntegral.integral_sub ((ii R R).sub (ii r R)) (ii R r),intervalIntegral.integral_sub (ii R R) (ii r R)]
  simp only [hh,self _ Rp,self _ rp,add_comm (r^2) (R^2),mid]
  unfold radialVacuum
  dsimp only [r,R,A,v]
  field_simp; ring

noncomputable def radialConstant : ℝ :=
  ((1-exp (-(criticalSlit/4)))^2/2)^2*exp (-1)/(8*π)

theorem radial_constant_pos : 0<radialConstant := by
  have t := critical_slit_value.1
  have e : exp (-(criticalSlit/4))<1 := Real.exp_lt_one_iff.2 (by linarith)
  unfold radialConstant
  have h : 0<1-exp (-(criticalSlit/4)) := by linarith
  positivity

theorem radial_vacuum_exterior {α t : ℝ} (ha : 2≤α) (ht : criticalSlit/2≤t) :
    let A := 4*π*α
    radialConstant*exp (2*A*t)/√(1+A*t) ≤ radialVacuum α t := by
  let A := 4*π*α
  let k := A*(1-√(1-1/α))
  let d := criticalSlit/4
  let b := 1/(4*√(1+A*t))
  have T := critical_slit_value.1
  have tp : 0≤t := by linarith
  have Ap : 0≤A := by dsimp [A]; positivity
  obtain ⟨h1,h2⟩ := cardy_gap_parameter ha
  have hk : 1≤k := h1
  have hA : k≤A := h2
  have d0 : 0≤d := by dsimp [d]; positivity
  have ss : 1≤√(1+A*t) := Real.one_le_sqrt.2 (by linarith only [mul_nonneg Ap tp])
  have b0 : 0≤b := by dsimp [b]; positivity
  have b1 : b≤2*π := by
    have h : b≤1 := (div_le_one (by positivity : 0<4*√(1+A*t))).2 (by linarith)
    linarith [Real.two_le_pi]
  have sec := angular_sector A k t d Ap (zero_le_one.trans hk) hA tp d0
    (by dsimp [d]; nlinarith only [ht,mul_le_mul_of_nonneg_right hk tp])
  have nn (x : ℝ) : 0≤chiral A k x := physical_chiral_nonneg ha x
  have non (θ : ℝ) : 0≤angular A k t θ := mul_nonneg (nn _) (nn _)
  have ct : Continuous (angular A k t) := by unfold angular chiral; fun_prop
  have H := intervalIntegral.integral_add_adjacent_intervals (ct.intervalIntegrable (μ:=volume) 0 b)
    (ct.intervalIntegrable b (2*π))
  have pos := intervalIntegral.integral_nonneg (μ:=volume) b1 (fun θ _ => non θ)
  rw [radial_vacuum_angular ha tp]
  apply (le_div_iff₀ (by positivity)).2
  have fr : radialConstant*exp (2*A*t)/√(1+A*t)*(2*π)=b*((1-exp (-d))^2/2)^2*exp (2*A*t-1) := by
    unfold radialConstant
    dsimp [b,d]; rw [sub_eq_add_neg (2*A*t),Real.exp_add]; field_simp [Real.pi_pos.ne',show √(1+A*t)≠0 by linarith only [ss]]; ring
  change _ ≤ ∫ θ in (0:ℝ)..2*π,angular A k t θ
  rw [fr]
  exact sec.trans (by linarith only [H,pos])

end ModularTwelve
