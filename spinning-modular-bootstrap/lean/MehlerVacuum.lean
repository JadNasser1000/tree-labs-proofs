import MehlerSmoothing

namespace ModularTwelve
open Real MeasureTheory

private theorem gaussian_moment {B D : ℝ} (bp : 0<B) (bd : B^2-D^2=1) (y v : ℝ) :
    (∫ x : ℝ, gaussianFactor B D x y*exp (v*x)) =
      √(1/B)*exp (-π/B*y^2+(D/B)*v*y+v^2/(4*π*B)) := by
  let b : ℂ := -(π*B:ℝ)
  let c : ℝ := 2*π*D*y+v
  let d : ℝ := -π*B*y^2
  have bn : b.re<0 := by dsimp [b]; simp; positivity
  have tr := integral_cexp_quadratic bn (c:ℂ) (d:ℂ)
  have E (x : ℝ) : ((gaussianFactor B D x y*exp (v*x):ℝ):ℂ)=Complex.exp (b*x^2+c*x+d) := by
    dsimp [gaussianFactor,b,c,d]; rw [←exp_add,Complex.ofReal_exp]; congr 1; push_cast; ring
  apply Complex.ofReal_injective
  rw [←integral_complex_ofReal]
  simp_rw [E]
  rw [tr]
  have pref : ((π:ℂ)/ -b)^(1/2:ℂ)=(√(1/B):ℂ) := by
    have eq : (π:ℂ)/ -b=((1/B:ℝ):ℂ) := by dsimp [b]; push_cast; field_simp
    rw [eq,Real.sqrt_eq_rpow,Complex.ofReal_cpow (by positivity : 0≤1/B)]
    push_cast; rfl
  rw [pref]
  simp only [Complex.ofReal_mul,Complex.ofReal_exp]
  apply congrArg (fun x : ℂ => (√(1/B):ℂ)*Complex.exp x)
  dsimp only [b,c,d]
  push_cast
  have b0 : (B:ℂ)≠0 := Complex.ofReal_ne_zero.mpr bp.ne'
  have p0 : (π:ℂ)≠0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have bd' := congrArg Complex.ofReal bd
  push_cast at bd'
  field_simp [b0,p0]
  linear_combination (norm:=ring_nf) -(4*(π:ℂ)^2*(y:ℂ)^2)*bd'

/-- Exact Gaussian smoothing of each real exponential entering the vacuum pairing,
including its normalization and contraction of the frequency. -/
theorem mehler_vacuum_exponential {h : ℝ} (hh : 0<h) (y v : ℝ × ℝ) :
    (∫ x : ℝ × ℝ,mehlerKernel h x y*exp (v.1*x.1+v.2*x.2))=
      1/cosh h * exp (-π*(sinh h/cosh h)*(y.1^2+y.2^2)+
        (v.1*y.1+v.2*y.2)/cosh h+(v.1^2+v.2^2)*(sinh h/cosh h)/(4*π)) := by
  let B := cosh h/sinh h
  let D := 1/sinh h
  have sp := sinh_pos_iff.2 hh
  have cp := cosh_pos h
  have bp : 0<B := div_pos cp sp
  have bd : B^2-D^2=1 := by dsimp [B,D]; field_simp; linarith only [cosh_sq_sub_sinh_sq h]
  let G := fun y v x => gaussianFactor B D x y*exp (v*x)
  have e (x : ℝ × ℝ) : mehlerKernel h x y*exp (v.1*x.1+v.2*x.2)=D*(G y.1 v.1 x.1*G y.2 v.2 x.2) := by
    dsimp only [mehlerKernel,G,B,D]; rw [exp_add]; ring
  simp_rw [e]
  rw [integral_const_mul]
  change D*(∫ p : ℝ × ℝ,G y.1 v.1 p.1*G y.2 v.2 p.2 ∂volume.prod volume)=_
  rw [integral_prod_mul]
  dsimp only [G]
  rw [gaussian_moment bp bd,gaussian_moment bp bd,mul_mul_mul_comm (√(1/B)) _ (√(1/B)),
    ←sq,Real.sq_sqrt (by positivity),←exp_add,←mul_assoc]
  dsimp [B,D]
  congr 1
  · field_simp
  · congr 1
    field_simp; ring

end ModularTwelve
