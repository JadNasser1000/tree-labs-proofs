import RealTail
import CuspVacuumMoment

namespace ModularTwelve
open Real Set Filter MeasureTheory
open scoped Topology

/-- The unprojected physical input has finite Bessel mass even after increasing
the vacuum frequency by π/16. -/
theorem real_seed_extra_bessel_mass {d : ℝ} (hd : 39≤d) :
    IntegrableOn (besselMass (4*π*(d/24)+π/16) (fun t => spinSeed d (2*(d/24)*t^2))) (Ioi 0) := by
  let a := 4*π*(d/24)+π/16
  let f := fun t : ℝ => spinSeed d (2*(d/24)*t^2)
  let b := π/16
  have dp : 0<d := by linarith
  have ap : 0<a := by dsimp [a]; positivity
  have bp : 0<b := by dsimp [b]; positivity
  obtain ⟨M,hM,dec⟩ := real_seed_strict_tail hd (show π/2<π by linarith only [pi_pos])
  have cc : Continuous f := (spin_seed_L1 hd).1.comp (by fun_prop)
  have mi : IntegrableOn (fun t : ℝ => (M/b)*exp (-b*t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr bp) 0).const_mul _
  have meas : Continuous (besselMass a f) := (cc.abs.mul (continuous_radial_i.comp (by fun_prop))).mul continuous_id
  apply mi.mono' meas.aestronglyMeasurable
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro t ht
  change 0<t at ht
  have E := dec (2*(d/24)*t^2) (by positivity)
  rw [show 3*(2*(d/24)*t^2)/d=(t/2)^2 by field_simp; ring,Real.sqrt_sq (by positivity)] at E
  obtain ⟨ip,up⟩ := radial_i_bounds (show 0≤2*a*t by positivity)
  change ‖|f t| *radialI (2*a*t)*t‖≤_
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have J := mul_le_mul E up ip.le (mul_nonneg hM (exp_pos _).le)
  change |f t| *radialI (2*a*t)≤_ at J
  rw [mul_assoc M _ _,←exp_add,show -(2*π*d/3+π/2)*(t/2)+2*a*t=-(2*b*t) by dsimp [a,b]; ring] at J
  have lin : b*t≤exp (b*t) := by linarith only [Real.add_one_le_exp (b*t)]
  have cancel : exp (-(2*b*t))*exp (b*t)=exp (-b*t) := by rw [←exp_add]; congr 1; ring
  have bx := mul_le_mul_of_nonneg_left lin (exp_pos (-(2*b*t))).le
  rw [←mul_assoc,cancel] at bx
  have R := mul_le_mul_of_nonneg_left bx hM
  calc
    _≤M*exp (-(2*b*t))*t := mul_le_mul_of_nonneg_right J ht.le
    _≤(M/b)*exp (-b*t) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ bp]
      linarith only [R]

/-- In particular the physical Hankel transform of the real seed is analytic
through, and beyond, the three imaginary vacuum nodes. -/
theorem seed_transform_vacuum_neighborhood {d : ℝ} (hd : 39≤d) :
    let a := 4*π*(d/24)
    let f := fun t : ℝ => spinSeed d (2*(d/24)*t^2)
    AnalyticOnNhd ℂ (radialHankel a f) {z : ℂ | |z.im|<(a+π/16)/a} := by
  dsimp only
  let a := 4*π*(d/24)
  let A := a+π/16
  let f := fun t : ℝ => spinSeed d (2*(d/24)*t^2)
  have dp : 0<d := by linarith
  have ap : 0<a := by dsimp [a]; positivity
  have Ap : 0<A := by dsimp [A]; positivity
  have fc : Continuous f := (spin_seed_L1 hd).1.comp (by fun_prop)
  have analytic := (radial_hankel_strip Ap.le fc.measurable (real_seed_extra_bessel_mass hd)).1
  have id (z : ℂ) : radialHankel a f z=((a/A:ℝ):ℂ)*radialHankel A f (((a/A:ℝ):ℂ)*z) := by
    have arg (t : ℝ) : ((2*A*t:ℝ):ℂ)*(((a/A:ℝ):ℂ)*z)=((2*a*t:ℝ):ℂ)*z := by
      rw [←mul_assoc,←Complex.ofReal_mul,show 2*A*t*(a/A)=2*a*t by field_simp]
    unfold radialHankel
    simp_rw [arg]
    rw [←mul_assoc ((a/A:ℝ):ℂ) ((2*A:ℝ):ℂ),←Complex.ofReal_mul,show a/A*(2*A)=2*a by field_simp]
  intro z hz
  have hz' : ((a/A:ℝ):ℂ)*z∈unitStrip := by
    change |(((a/A:ℝ):ℂ)*z).im|<1
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,abs_mul,abs_of_pos (div_pos ap Ap)]
    change |z.im|<A/a at hz
    rw [div_mul_eq_mul_div,div_lt_one Ap]
    linarith only [(lt_div_iff₀ ap).mp hz]
  have H := (analytic _ hz').comp (show AnalyticAt ℂ (fun x : ℂ => ((a/A:ℝ):ℂ)*x) z from analyticAt_const.mul analyticAt_id)
  rw [show radialHankel a f=(fun w : ℂ => ((a/A:ℝ):ℂ)*radialHankel A f (((a/A:ℝ):ℂ)*w)) from funext id]
  exact analyticAt_const.mul H

end ModularTwelve

