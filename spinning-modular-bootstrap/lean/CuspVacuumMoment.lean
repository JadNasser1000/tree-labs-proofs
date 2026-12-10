import CuspRadius

namespace ModularTwelve
open Real Set MeasureTheory

theorem radial_j_imaginary {x : ℝ} (hx : 0≤x) : radialJ ((x:ℂ)*Complex.I)=(radialI x:ℂ) := by
  have eq := angular_chiral_product x 0
  simp [Real.sqrt_sq_eq_abs,abs_of_nonneg hx] at eq
  have id (θ : ℝ) : Complex.cos (((x:ℂ)*Complex.I)*(cos θ:ℂ))=(cosh (x*cos θ):ℂ) := by
    rw [show ((x:ℂ)*Complex.I)*(cos θ:ℂ)=((x*cos θ:ℝ):ℂ)*Complex.I by push_cast; ring,
      Complex.cos_mul_I,Complex.ofReal_cosh]
  unfold radialJ
  simp_rw [id]
  rw [intervalIntegral.integral_ofReal,←Complex.ofReal_div,eq]

/-- The denominator-one three-node vacuum is the signed Cardy moment. -/
theorem principal_vacuum_moment {α : ℝ} (ha : 2≤α) {f : ℝ → ℝ} (fc : Continuous f)
    (mass : IntegrableOn (besselMass (4*π*α) f) (Ioi 0)) :
    (cuspVacuumEvaluation α 0 (radialHankel (4*π*α) f)).re =
    2*(4*π*α)*(∫ t in Ioi (0:ℝ), f t*radialVacuum α t*t) := by
  let A := 4*π*α
  have ap : 0<α := by linarith
  have Ap : 0<A := by dsimp [A]; positivity
  let m (u t : ℝ) := f t*radialI (2*A*t*u)*t
  let H := radialHankel A f
  have eq (u t : ℝ) (hu : 0≤u) (ht : 0<t) :
      radialJ (((2*A*t:ℝ):ℂ)*((u:ℂ)*Complex.I))=(radialI (2*A*t*u):ℂ) := by
    rw [←mul_assoc,←Complex.ofReal_mul,radial_j_imaginary (by positivity)]
  have val (u : ℝ) (hu : 0≤u) : H ((u:ℂ)*Complex.I)=((2*A*(∫ t in Ioi (0:ℝ),m u t):ℝ):ℂ) := by
    have e := setIntegral_congr_fun (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi
      (f:=fun t : ℝ => (f t:ℂ)*radialJ (((2*A*t:ℝ):ℂ)*((u:ℂ)*Complex.I))*(t:ℂ))
      (g:=fun t : ℝ => (m u t:ℂ)) (fun t ht => by dsimp only; rw [eq u t hu ht]; simp [m])
    unfold H radialHankel
    rw [e,integral_complex_ofReal]; push_cast; rfl
  have mi (u : ℝ) (hu : 0≤u) (h1 : u≤1) : IntegrableOn (m u) (Ioi 0) := by
    have cc : Continuous (m u) := (fc.mul (continuous_radial_i.comp (by fun_prop))).mul continuous_id
    apply mass.mono' cc.aestronglyMeasurable
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro t ht
    change 0<t at ht
    have strip := radial_j_strip (show 0≤2*A*t by exact mul_nonneg (by positivity) ht.le)
      (z:=(u:ℂ)*Complex.I) (by simpa [abs_of_nonneg hu] using h1)
    rw [eq u t hu ht,Complex.norm_real] at strip
    simp only [m,besselMass,Real.norm_eq_abs,abs_mul,abs_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left strip (abs_nonneg _)) ht.le
  let u := √(1-1/(2*α))
  let v := √(1-1/α)
  have up : 0≤u := sqrt_nonneg _
  have vp : 0≤v := sqrt_nonneg _
  have u1 : u≤1 := sqrt_le_one.2 (by linarith [one_div_pos.mpr (show 0<2*α by positivity)])
  have v1 : v≤1 := sqrt_le_one.2 (by linarith [one_div_pos.mpr ap])
  have add := integral_add ((mi 1 zero_le_one le_rfl).sub ((mi u up u1).const_mul 2)) (mi v vp v1)
  have sub := integral_sub (mi 1 zero_le_one le_rfl) ((mi u up u1).const_mul 2)
  simp only [Pi.sub_apply] at add
  have e (t : ℝ) : f t*radialVacuum α t*t=m 1 t-2*m u t+m v t := by dsimp [m,radialVacuum,u,v,A]; ring
  change (H Complex.I-((2*cos 0:ℝ):ℂ)*H ((u:ℂ)*Complex.I)+H ((v:ℂ)*Complex.I)).re=_
  have one := val 1 zero_le_one
  simp only [Complex.ofReal_one,one_mul] at one
  rw [one,val u up,val v vp]
  simp only [cos_zero,mul_one,Complex.add_re,Complex.sub_re,←Complex.ofReal_mul,Complex.ofReal_re]
  simp_rw [e]
  rw [add,sub,integral_const_mul]
  dsimp only [A]; ring
end ModularTwelve

