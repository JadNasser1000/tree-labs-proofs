import ShiftedTrial
import CuspVacuumMoment
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

namespace ModularTwelve
open Real Set MeasureTheory

/-- Absolute Cardy mass follows directly from the physical tail at the target charge. -/
theorem trial_bessel_mass {d : ℝ} (dp : 0<d) {g : ℝ → ℝ} (gc : ContinuousOn g (Ici 0))
    (tail : SpinlessTail (d/24) g) :
    IntegrableOn (besselMass (4*π*(d/24)) (fun t => g (2*(d/24)*t^2))) (Ioi 0) := by
  let a := 4*π*(d/24)
  let f := fun t : ℝ => g (2*(d/24)*t^2)
  let b := π/4
  have ap : 0<a := by dsimp [a]; positivity
  have bp : 0<b := by dsimp [b]; positivity
  obtain ⟨M,hM,dec⟩ := tail
  have cc : Continuous f := gc.comp_continuous (by fun_prop) (fun t => show 0≤2*(d/24)*t^2 by positivity)
  have mi : IntegrableOn (fun t : ℝ => (M/b)*exp (-b*t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr bp) 0).const_mul _
  have meas : Continuous (besselMass a f) := (cc.abs.mul (continuous_radial_i.comp (by fun_prop))).mul continuous_id
  apply mi.mono' meas.aestronglyMeasurable
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro t ht
  change 0<t at ht
  have E := dec (2*(d/24)*t^2) (by positivity)
  rw [show 24*(d/24)=d by ring] at E
  rw [show 3*(2*(d/24)*t^2)/d=(t/2)^2 by field_simp; ring,Real.sqrt_sq (by positivity)] at E
  obtain ⟨ip,up⟩ := radial_i_bounds (show 0≤2*a*t by positivity)
  change ‖|f t| *radialI (2*a*t)*t‖≤_
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have J := mul_le_mul E up ip.le (mul_nonneg hM (exp_pos _).le)
  change |f t| *radialI (2*a*t)≤_ at J
  rw [mul_assoc M _ _,←exp_add,show -(d*(2*π/3)+π)*(t/2)+2*a*t=-(2*b*t) by dsimp [a,b]; ring] at J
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

/-- Absolute convergence of the physical signed energy integral at the target
charge, including all three Bessel terms. -/
theorem trial_vacuum_integrable {d : ℝ} (hd : 48≤d) {g : ℝ → ℝ} (gc : ContinuousOn g (Ici 0))
    (tail : SpinlessTail (d/24) g) :
    IntegrableOn (fun E => g E*spinVacWeight (d/24) E) (Ioi 0) := by
  obtain ⟨M,mp,bound⟩ := tail
  have dp : 0<d := by linarith only [hd]
  let b := π*√(3/d)
  have bp : 0<b := by dsimp [b]; positivity
  have mi : IntegrableOn (fun E : ℝ => exp (-(b*√E))) (Ioi 0) := by
    simpa [sqrt_eq_rpow,neg_mul] using (integrableOn_rpow_mul_exp_neg_mul_rpow
      (s:=0) (p:=1/2) (b:=b) (by norm_num) (by norm_num) bp)
  have cw : Continuous (spinVacWeight (d/24)) :=
    ((continuous_radial_i.comp (by fun_prop)).sub
      (continuous_const.mul (continuous_radial_i.comp (by fun_prop)))).add (continuous_radial_i.comp (by fun_prop))
  have gm := ((gc.mono (Ioi_subset_Ici_self (a:=0))).mul cw.continuousOn).aestronglyMeasurable (μ:=volume) measurableSet_Ioi
  apply (mi.const_mul (4*M)).mono' gm
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro E hp
  have ep : 0<E := hp
  let x := √(3*E/d)
  let v := 4*π*√(E*(2*(d/24)))
  have fac : x=√(3/d)*√E := by
    rw [←sqrt_mul (show 0≤3/d by positivity)]; dsimp only [x]; congr 1; ring
  have vr : v=(d*(2*π/3))*x := by
    apply (sq_eq_sq₀ (by dsimp [v]; positivity) (by dsimp [x]; positivity)).mp
    dsimp only [v,x]; simp only [mul_pow,sq_sqrt (show 0≤E*(2*(d/24)) by positivity),sq_sqrt (show 0≤3*E/d by positivity)]
    field_simp; ring
  have cb (j : ℝ) (hj : 0 ≤ j) : radialI (4*π*√(E*(2*(d/24)-j)))≤exp v := by
    apply (radial_i_bounds (show 0≤4*π*√(E*(2*(d/24)-j)) by positivity)).2.trans
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sub_le_self _ hj) ep.le)) (by positivity)
  have one := radial_i_bounds (show 0≤v by dsimp [v]; positivity)
  have B : |spinVacWeight (d/24) E|≤4*exp v := by
    have i1 := (radial_i_bounds (show 0≤4*π*√(E*(2*(d/24)-1)) by positivity)).1
    have i2 := (radial_i_bounds (show 0≤4*π*√(E*(2*(d/24)-2)) by positivity)).1
    unfold spinVacWeight; rw [abs_le]
    constructor <;> linarith only [one.1,one.2,i1,i2,cb 1 (by norm_num),cb 2 (by norm_num)]
  have F := bound E ep.le
  rw [show 24*(d/24)=d by ring] at F
  change |g E|≤M*exp (-(d*(2*π/3)+π)*x) at F
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
  apply (mul_le_mul F B (abs_nonneg _) (mul_nonneg mp (exp_pos _).le)).trans_eq
  rw [show (M*exp (-(d*(2*π/3)+π)*x))*(4*exp v)=(4*M)*(exp (-(d*(2*π/3)+π)*x)*exp v) by ring,
    ←exp_add,vr,show -(d*(2*π/3)+π)*x+d*(2*π/3)*x= -(π*x) by ring,fac]
  dsimp only [b]; congr 2; ring

end ModularTwelve
