import CutProduct
import TubeGeometry

namespace ModularTwelve.Cut
open Real Set Filter
open scoped Topology ComplexConjugate

theorem real_seed_continuous (A : Comb) : Continuous (realSeed A) := by
  exact Complex.continuous_re.comp ((half_plane_seed_holomorphic A).continuousOn.comp_continuous (by fun_prop)
    (fun x => show 0<(((cosh (π*x):ℝ):ℂ)).re from cosh_pos _))

noncomputable def stripSeed (A : Comb) (z : ℂ) := halfPlane A (Complex.cosh ((π:ℂ)*z))

private theorem strip_components (z : ℂ) :
    (Complex.cosh ((π:ℂ)*z)).re=cosh (π*z.re)*cos (π*z.im) ∧
    (Complex.cosh ((π:ℂ)*z)).im=sinh (π*z.re)*sin (π*z.im) := by
  rw [show (π:ℂ)*z=((π*z.re:ℝ):ℂ)+((π*z.im:ℝ):ℂ)*Complex.I by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]]
  rw [Complex.cosh_add,Complex.cosh_mul_I,Complex.sinh_mul_I,←Complex.ofReal_cosh,
    ←Complex.ofReal_sinh,←Complex.ofReal_sin,←Complex.ofReal_cos]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,mul_one,sub_zero,zero_add,add_zero,and_self]

theorem strip_seed_holomorphic (A : Comb) :
    DifferentiableOn ℂ (stripSeed A) {z : ℂ | |z.im|<1/2} := by
  apply (half_plane_seed_holomorphic A).comp (by fun_prop)
  intro z hz
  have h := abs_lt.mp (show |z.im|<1/2 from hz)
  change 0<(Complex.cosh ((π:ℂ)*z)).re
  rw [(strip_components z).1]
  apply mul_pos (cosh_pos _) (cos_pos_of_mem_Ioo ⟨?_,?_⟩)
  · nlinarith only [mul_lt_mul_of_pos_left h.1 pi_pos]
  · nlinarith only [mul_lt_mul_of_pos_left h.2 pi_pos]

theorem strip_seed_real (A : Comb) (x : ℝ) :
    stripSeed A (x:ℂ)=(realSeed A x:ℂ) := by
  unfold stripSeed
  rw [←Complex.ofReal_mul,←Complex.ofReal_cosh,half_plane_real A]

/-- Uniform horizontal decay on the closed half-width strip, including the two walls. -/
theorem strip_seed_decay (A : Comb) {z : ℂ} (hz : |z.im|≤1/2) :
    ‖stripSeed A z‖≤4*exp (-(π*|z.re|)) := by
  let X := Complex.cosh ((π:ℂ)*z)
  let a := π*z.re
  let b := π*z.im
  obtain ⟨re,im⟩ := strip_components z
  change X.re=cosh a*cos b at re
  change X.im=sinh a*sin b at im
  have h := abs_le.mp hz
  have cb : 0≤cos b := by
    apply cos_nonneg_of_mem_Icc
    dsimp [b]; constructor <;> nlinarith only [mul_le_mul_of_nonneg_left h.1 pi_pos.le,mul_le_mul_of_nonneg_left h.2 pi_pos.le]
  have ch := cosh_pos a
  have xb := half_plane_seed_bound A (X:=X) (re.symm ▸ mul_nonneg ch.le cb)
  have norm : ‖1+X‖=cosh a+cos b := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,re,im]
    linear_combination (sin b)^2*(Real.sinh_sq a)+((cosh a)^2-1)*(Real.sin_sq_add_cos_sq b)
  rw [norm] at xb
  apply xb.trans
  rw [exp_neg,←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (exp_pos _)]
  have e : exp (π*|z.re|)≤2*cosh a := by
    have H : exp |a|≤2*cosh |a| := by rw [cosh_eq]; linarith only [(exp_pos (-|a|)).le]
    rw [Real.cosh_abs] at H
    rwa [show π*|z.re|=|a| by dsimp [a]; rw [abs_mul,abs_of_pos pi_pos]]
  linarith

noncomputable def rowSeed (A : Comb) (y : ℝ) (z : ℂ) :=
  halfPlane A (coshRoot ((π:ℂ)^2*(z^2+(y:ℂ)^2)))

private theorem tube_root (z : ℂ) (y : ℝ) : ∃ w : ℂ, w^2=z^2+(y:ℂ)^2 ∧
    |w.im|≤|z.im| ∧ |z.re|+|y|≤2*(|w.re|+|z.im|) := by
  let Z := z^2+(y:ℂ)^2
  let w := Z^((2:ℂ)⁻¹)
  have sq : w^2=Z := Complex.cpow_nat_inv_pow Z (by norm_num)
  have re := congrArg Complex.re sq
  have im := congrArg Complex.im sq
  change (w^2).re=Z.re at re
  change (w^2).im=Z.im at im
  simp only [Z,pow_two,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at re
  simp only [Z,pow_two,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,add_zero] at im
  have uv : w.re*w.im=z.re*z.im := by linarith only [im,mul_comm w.im w.re,mul_comm z.im z.re]
  have ord : w.im^2≤z.im^2 := by
    by_contra! h
    have non : 0<w.im^2+z.re^2 := by linarith only [sq_nonneg z.im,sq_nonneg z.re,h]
    have b := mul_pos (sub_pos.mpr h) non
    nlinarith only [b,congrArg (fun t : ℝ => t^2) uv,mul_nonneg (sq_nonneg y) (sq_nonneg w.im),congrArg (fun t : ℝ => t*w.im^2) re]
  have major : z.re^2+y^2≤(|w.re|+|z.im|)^2 := by
    nlinarith only [re,sq_abs w.re,sq_abs z.im,sq_nonneg w.im,mul_nonneg (abs_nonneg w.re) (abs_nonneg z.im)]
  have rx : |z.re|≤|w.re|+|z.im| := le_of_sq_le_sq (by nlinarith only [major,sq_abs z.re,sq_nonneg y]) (by positivity)
  have ry : |y|≤|w.re|+|z.im| := le_of_sq_le_sq (by nlinarith only [major,sq_abs y,sq_nonneg z.re]) (by positivity)
  exact ⟨w,sq,le_of_sq_le_sq (by simpa only [sq_abs] using ord) (abs_nonneg _),by linarith only [rx,ry]⟩

private theorem tube_id {z w : ℂ} {y : ℝ} (sq : w^2=z^2+(y:ℂ)^2) :
    coshRoot ((π:ℂ)^2*(z^2+(y:ℂ)^2))=Complex.cosh ((π:ℂ)*w) := by
  rw [←sq,←mul_pow,cosh_root_square]

theorem shifted_radial_holomorphic (A : Comb) (y : ℝ) :
    DifferentiableOn ℂ (rowSeed A y) {z : ℂ | |z.im|<1/2} := by
  apply (half_plane_seed_holomorphic A).comp (cosh_root_entire.differentiableOn.comp (by fun_prop) (mapsTo_univ _ _))
  intro z hz
  obtain ⟨w,sq,wi,_⟩ := tube_root z y
  change 0<(coshRoot ((π:ℂ)^2*(z^2+(y:ℂ)^2))).re
  rw [tube_id sq]
  have pos := abs_lt.mp (wi.trans_lt (show |z.im|<1/2 from hz))
  have eq : (Complex.cosh ((π:ℂ)*w)).re=cosh (π*w.re)*cos (π*w.im) := by
    rw [show (π:ℂ)*w=((π*w.re:ℝ):ℂ)+((π*w.im:ℝ):ℂ)*Complex.I by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]]
    rw [Complex.cosh_add,Complex.cosh_mul_I,Complex.sinh_mul_I,←Complex.ofReal_cosh,←Complex.ofReal_sinh,←Complex.ofReal_sin,←Complex.ofReal_cos]
    simp only [Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,mul_one,sub_zero,add_zero]
  rw [eq]
  exact mul_pos (cosh_pos _) (cos_pos_of_mem_Ioo ⟨by nlinarith only [mul_lt_mul_of_pos_left pos.1 pi_pos],by nlinarith only [mul_lt_mul_of_pos_left pos.2 pi_pos]⟩)

theorem shifted_radial_bound (A : Comb) (y : ℝ) {z : ℂ} (hz : |z.im|≤1/2) :
    ‖rowSeed A y z‖≤4*exp (π/2)*exp (-(π/2)*|z.re|)*exp (-(π/2)*|y|) := by
  obtain ⟨w,sq,wi,geo⟩ := tube_root z y
  unfold rowSeed
  rw [tube_id sq]
  have b := strip_seed_decay A (wi.trans hz)
  apply b.trans
  rw [mul_assoc (4*_),←Real.exp_add,mul_assoc,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
  nlinarith only [mul_le_mul_of_nonneg_left geo pi_pos.le,mul_le_mul_of_nonneg_left hz pi_pos.le]

theorem shifted_radial_real (A : Comb) (x y : ℝ) :
    rowSeed A y (x:ℂ)=(realSeed A (√(x^2+y^2)):ℂ) := by
  have sq : (((√(x^2+y^2):ℝ):ℂ))^2=(x:ℂ)^2+(y:ℂ)^2 := by exact_mod_cast Real.sq_sqrt (show 0≤x^2+y^2 by positivity)
  unfold rowSeed
  rw [tube_id sq,←Complex.ofReal_mul,←Complex.ofReal_cosh,half_plane_real A]
end ModularTwelve.Cut
