import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace ModularTwelve
open MeasureTheory Real

noncomputable def gaussianFactor (B D x y : ℝ) :=
  exp (-π*B*(x^2+y^2)+2*π*D*x*y)

noncomputable def character (v x : ℝ) :=
  Complex.exp ((-2*π*v*x:ℝ)*Complex.I)

private theorem gaussian_transform {B D : ℝ} (bp : 0<B) (bd : B^2-D^2=1) (y v : ℝ) :
    (∫ x : ℝ,(gaussianFactor B D x y:ℂ)*character v x)=
      ((π:ℂ)/(π*B))^(1/2:ℂ)*Complex.exp ((-(π/B)*(y^2+v^2):ℝ)-
        ((2*π*D/B*y*v:ℝ):ℂ)*Complex.I) := by
  let b : ℂ := -(π*B:ℝ)
  let c : ℂ := ((2*π*D*y:ℝ):ℂ)-((2*π*v:ℝ):ℂ)*Complex.I
  let d : ℂ := ((-π*B*y^2:ℝ):ℂ)
  have bn : b.re<0 := by dsimp [b]; simp; positivity
  have eq (x : ℝ) : (gaussianFactor B D x y:ℂ)*character v x=Complex.exp (b*x^2+c*x+d) := by
    dsimp [gaussianFactor,character,b,c,d]
    rw [Complex.ofReal_exp,←Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [eq]
  rw [integral_cexp_quadratic bn]
  have p0 : (π:ℂ)≠0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have b0 : (B:ℂ)≠0 := Complex.ofReal_ne_zero.mpr bp.ne'
  have hbd := congrArg Complex.ofReal bd
  push_cast at hbd
  dsimp only [b,c,d]
  push_cast
  simp only [neg_neg]
  apply congrArg (fun x : ℂ => ((π:ℂ)/(π*B))^(1/2:ℂ)*Complex.exp x)
  field_simp [p0,b0]
  ring_nf
  simp only [Complex.I_sq]
  linear_combination (norm:=ring_nf) (-4*(y:ℂ)^2)*hbd

private theorem gaussian_commutes {B D : ℝ} (bp : 0<B) (bd : B^2-D^2=1) (y v : ℝ) :
    (∫ x : ℝ,(gaussianFactor B D x y:ℂ)*character v x)=
      ∫ x : ℝ,(gaussianFactor B D x v:ℂ)*character y x := by
  rw [gaussian_transform bp bd,gaussian_transform bp bd]
  rw [add_comm (y^2),show 2*π*D/B*y*v=2*π*D/B*v*y by ring]

noncomputable def mehlerKernel (h : ℝ) (x y : ℝ × ℝ) :=
  let B := cosh h/sinh h
  let D := 1/sinh h
  D*(gaussianFactor B D x.1 y.1*gaussianFactor B D x.2 y.2)

noncomputable def planePhase (v x : ℝ × ℝ) := character v.1 x.1*character v.2 x.2

/-- Equality of the two plane Fourier transforms of the actual symmetric oscillator
kernel at arbitrary real frequencies and positions, with the standard 2π normalization. -/
theorem mehler_plane_fourier (h : ℝ) (hh : 0<h) (y v : ℝ × ℝ) :
    (∫ x : ℝ × ℝ,(mehlerKernel h x y:ℂ)*planePhase v x)=
      ∫ x : ℝ × ℝ,(mehlerKernel h x v:ℂ)*planePhase y x := by
  let B := cosh h/sinh h
  let D := 1/sinh h
  have sh : 0<sinh h := sinh_pos_iff.2 hh
  have bp : 0<B := div_pos (cosh_pos _) sh
  have bd : B^2-D^2=1 := by
    dsimp [B,D]; field_simp
    linarith only [cosh_sq_sub_sinh_sq h]
  let T := fun (y v x : ℝ) => (gaussianFactor B D x y:ℂ)*character v x
  have sep (y v : ℝ × ℝ) :
      (∫ x : ℝ × ℝ,(mehlerKernel h x y:ℂ)*planePhase v x)=
        (D:ℂ)*((∫ x : ℝ,T y.1 v.1 x)*(∫ x : ℝ,T y.2 v.2 x)) := by
    have eq (x : ℝ × ℝ) : (mehlerKernel h x y:ℂ)*planePhase v x =
        (D:ℂ)*(T y.1 v.1 x.1*T y.2 v.2 x.2) := by
      dsimp only [mehlerKernel,planePhase,T,B,D]; push_cast; ring
    simp_rw [eq]
    rw [integral_const_mul]
    change _ = _*((∫ x,T y.1 v.1 x)*(∫ x,T y.2 v.2 x))
    rw [←integral_prod_mul (μ:=volume) (ν:=volume) (T y.1 v.1) (T y.2 v.2)]
    rfl
  rw [sep,sep]
  dsimp [T]
  rw [gaussian_commutes bp bd y.1 v.1,gaussian_commutes bp bd y.2 v.2]

/-- Real-space completion of the square gives the positive Gaussian majorant and
the displaced center used in the exterior-sign comparison. -/
theorem mehler_factorization {h : ℝ} (hh : 0<h) (x y : ℝ × ℝ) :
    mehlerKernel h x y = (1/sinh h)*exp (-π*(sinh h/cosh h)*(x.1^2+x.2^2))*
      exp (-π*(cosh h/sinh h)*((y.1-x.1/cosh h)^2+(y.2-x.2/cosh h)^2)) := by
  dsimp [mehlerKernel,gaussianFactor]
  rw [mul_assoc (1/sinh h) (exp _) (exp _),←Real.exp_add,←Real.exp_add]
  congr 2
  have S : sinh h≠0 := (sinh_pos_iff.2 hh).ne'
  have C : cosh h≠0 := (cosh_pos h).ne'
  field_simp
  linear_combination (norm:=ring_nf) -((x.1)^2+(x.2)^2)*(cosh_sq_sub_sinh_sq h)

end ModularTwelve
