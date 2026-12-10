import CutContour
import HankelTail

namespace ModularTwelve.Cut
open MeasureTheory Real Set Filter
open scoped Topology

private theorem row_bound (A : Comb) (y k : ℝ) (hk : 0≤k) :
    |∫ x : ℝ,realSeed A (√(y^2+x^2))*cos (k*x)|≤
      4*exp (π/2)*exp (-(π/2)*|y|)*horizontalMass*exp (-k/2) := by
  let b := π/2
  let M := 4*exp b*exp (-b*|y|)
  let F (z : ℂ) := rowSeed A y z*Complex.exp ((k:ℂ)*z*Complex.I)
  have bp : 0<b := by dsimp [b]; positivity
  have mp : 0≤M := by dsimp [M]; positivity
  have hol : DifferentiableOn ℂ F {z : ℂ | |z.im|<1/2} :=
    (shifted_radial_holomorphic A y).mul (by fun_prop)
  have B (x t : ℝ) (ht : t∈Icc 0 (1/2:ℝ)) :
      ‖F ((x:ℂ)+(t:ℂ)*Complex.I)‖≤(M*exp (-k*t))*exp (-b*|x|) := by
    have strip := shifted_radial_bound A y (z:=(x:ℂ)+(t:ℂ)*Complex.I)
      (by simpa [abs_of_nonneg ht.1] using ht.2)
    simp only [Complex.add_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero,Complex.ofReal_re] at strip
    unfold F
    rw [norm_mul,Complex.norm_exp]
    have phase : (((k:ℂ)*((x:ℂ)+(t:ℂ)*Complex.I))*Complex.I).re= -k*t := by
      simp [Complex.mul_re,Complex.mul_im]
    rw [phase]
    apply (mul_le_mul_of_nonneg_right strip (exp_pos _).le).trans_eq
    dsimp [M,b]; ring
  have mI := exp_abs_integrable bp
  have rowI (t : ℝ) (ht : t∈Ico 0 (1/2:ℝ)) : Integrable (fun x : ℝ => F ((x:ℂ)+(t:ℂ)*Complex.I)) := by
    have cc := hol.continuousOn.comp_continuous (show Continuous (fun x : ℝ => (x:ℂ)+(t:ℂ)*Complex.I) by fun_prop)
      (fun x => by change |((x:ℂ)+(t:ℂ)*Complex.I).im|<1/2; simpa [abs_of_nonneg ht.1] using ht.2)
    exact (mI.const_mul _).mono' cc.aestronglyMeasurable (ae_of_all _ (fun x => B x t ⟨ht.1,ht.2.le⟩))
  have shifted (t : ℝ) (ht : t∈Ioo 0 (1/2:ℝ)) :
      ‖∫ x : ℝ,F (x:ℂ)‖≤M*horizontalMass*exp (-k*t) := by
    have H := horizontal_shift bp mp ht.1.le ht.2 hol (fun x u hu => by
      have base := B x u ⟨hu.1,hu.2.trans ht.2.le⟩
      exact base.trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right mp (Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hk hu.1]))) (exp_pos _).le))
    rw [H]
    have c := norm_integral_le_of_norm_le (mI.const_mul (M*exp (-k*t))) (ae_of_all _ (fun x => B x t ⟨ht.1.le,ht.2.le⟩))
    rw [integral_const_mul] at c
    apply c.trans_eq
    dsimp only [horizontalMass,b]; ring
  have cont : Continuous (fun t : ℝ => M*horizontalMass*exp (-k*t)) := by fun_prop
  have limit := ge_of_tendsto (cont.continuousWithinAt (s:=Iio (1/2:ℝ)) (x:=1/2))
    (eventually_of_mem (Ioo_mem_nhdsLT (show (0:ℝ)<1/2 by norm_num)) shifted)
  have int : Integrable (fun x : ℝ => F (x:ℂ)) := by simpa using rowI 0 ⟨le_rfl,by norm_num⟩
  have re (x : ℝ) : (F (x:ℂ)).re=realSeed A (√(y^2+x^2))*cos (k*x) := by
    unfold F
    rw [shifted_radial_real A,←Complex.ofReal_mul,Complex.exp_mul_I]
    rw [←Complex.ofReal_cos,←Complex.ofReal_sin]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero,add_comm (x^2) (y^2)]
  simp_rw [←re]
  change |∫ x : ℝ,RCLike.re (F (x:ℂ))|≤_
  rw [integral_re int]
  exact (Complex.abs_re_le_norm _).trans (by simpa [M,b,div_eq_mul_inv] using limit)

private theorem plane_wave_bound (A : Comb) {k : ℝ} (hk : 0≤k) :
    let f := fun p : ℝ × ℝ => realSeed A (√(p.1^2+p.2^2))*cos (k*p.2)
    Integrable f ∧ |∫ p,f p|≤transformTailConstant*exp (-k/2) := by
  let b := π/2
  let f := fun p : ℝ × ℝ => realSeed A (√(p.1^2+p.2^2))*cos (k*p.2)
  have bp : 0<b := by dsimp [b]; positivity
  have cc : Continuous f := ((real_seed_continuous A).comp (by fun_prop)).mul (by fun_prop)
  have mi := exp_abs_integrable bp
  have fi : Integrable f := by
    apply ((mi.mul_prod mi).const_mul (4*exp b)).mono' cc.aestronglyMeasurable
    filter_upwards with p
    have B := shifted_radial_bound A p.1 (z:=(p.2:ℂ)) (by norm_num)
    rw [shifted_radial_real A,Complex.norm_real,Real.norm_eq_abs] at B
    dsimp only [f]
    rw [Real.norm_eq_abs,abs_mul]
    apply (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans
    simpa only [add_comm (p.2^2) (p.1^2),Complex.ofReal_re,b,mul_assoc,mul_left_comm,mul_comm] using B
  refine ⟨fi,?_⟩
  change |∫ p,f p|≤_
  rw [←Real.norm_eq_abs]
  change ‖∫ p,f p ∂volume.prod volume‖≤_
  rw [integral_prod _ fi]
  have bound (y : ℝ) : ‖∫ x : ℝ, f (y,x)‖ ≤ (4*exp b*horizontalMass*exp (-k/2))*exp (-b*|y|) := by
    rw [Real.norm_eq_abs]
    apply (row_bound A y k hk).trans_eq; dsimp only [b]; ring
  have H := norm_integral_le_of_norm_le (mi.const_mul (4*exp b*horizontalMass*exp (-k/2))) (ae_of_all _ bound)
  rw [integral_const_mul] at H
  exact H.trans_eq (by dsimp [transformTailConstant,horizontalMass,b]; ring)

noncomputable def energySeed (A : Comb) (α E : ℝ) := realSeed A (√(E/α))

/-- Uniform physical Hankel return of the product with the prescribed interval
of sites removed. The energy normalization can be chosen independently of d. -/
theorem return_bound (A : Comb) {α x : ℝ} (ap : 0<α) (hx : 0≤x) :
    |spinTransform (energySeed A α) (α*x^2)|≤(2*α)*transformTailConstant*exp (-(2*π*α)*x) := by
  let k := 4*π*α*x
  let T := α*x^2
  have kp : 0≤k := by dsimp [k]; positivity
  let f := fun p : ℝ × ℝ => realSeed A (√(p.1^2+p.2^2))*cos (k*p.2)
  let G := fun E : ℝ => energySeed A α E*spinJ (4*π*√(E*T))
  have cc : Continuous f := ((real_seed_continuous A).comp (by fun_prop)).mul (by fun_prop)
  obtain ⟨fi,B⟩ := plane_wave_bound A kp
  have mean (r : ℝ) (hr : 0<r) :
      (∫ θ in (0:ℝ)..2*π,f (r*cos θ,r*sin θ))=2*π*G (α*r^2) := by
    have sq (θ : ℝ) : (r*cos θ)^2+(r*sin θ)^2=r^2 := by nlinarith only [congrArg (fun v : ℝ => r^2*v) (Real.sin_sq_add_cos_sq θ)]
    have eq (θ : ℝ) : f (r*cos θ,r*sin θ)=realSeed A r*cos (0*cos θ+(k*r)*sin θ) := by
      dsimp [f]; rw [sq,Real.sqrt_sq hr.le]; ring_nf
    simp_rw [eq]
    rw [intervalIntegral.integral_const_mul,spin_cosine_rotation]
    have a : √(0^2+(k*r)^2)=k*r := by rw [zero_pow (by norm_num),zero_add,Real.sqrt_sq (by positivity)]
    have b : 4*π*√(α*r^2*T)=k*r := by
      rw [show α*r^2*T=(α*r*x)^2 by dsimp [T]; ring,Real.sqrt_sq (by positivity)]; dsimp only [k]; ring
    have e : √((α*r^2)/α)=r := by rw [show (α*r^2)/α=r^2 by field_simp,Real.sqrt_sq hr.le]
    dsimp [G,energySeed]; rw [a,b,e]; ring
  have id := plane_to_energy ap f cc fi G mean
  have eq : spinTransform (energySeed A α) T=(2*α)*(∫ p,f p) := by
    rw [id]
    change 2*π*(∫ E in Ioi (0:ℝ),G E)=(2*α)*((π/α)*(∫ E in Ioi (0:ℝ),G E))
    rw [←mul_assoc,show 2*α*(π/α)=2*π by field_simp]
  change |spinTransform (energySeed A α) T|≤_
  rw [eq,abs_mul,abs_of_pos (by positivity : 0<2*α)]
  apply (mul_le_mul_of_nonneg_left B (by positivity : 0≤2*α)).trans_eq
  rw [show -k/2= -(2*π*α)*x by dsimp [k]; ring]
  ring

end ModularTwelve.Cut
