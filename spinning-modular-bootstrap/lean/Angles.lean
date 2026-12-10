import StripBoundary
import WallTransport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

namespace ModularTwelve
open Real Complex Set MeasureTheory
noncomputable def wallAngle (b y : ℝ) := π + 2*Real.arctan (y/b)

private theorem angular_circle {b : ℝ} (hb : 0 < b) (y : ℝ) :
    circleMap 0 1 (wallAngle b y) = ((y:ℂ)-(b:ℂ)*I)/((y:ℂ)+(b:ℂ)*I) := by
  let t := y/b
  have hs := Real.sin_arctan t
  have hc := Real.cos_arctan t
  have h0 : 0 < 1+t^2 := by positivity
  have hr := Real.sqrt_pos.mpr h0
  have den : y^2+b^2 ≠ 0 := by positivity
  have hsq := Real.sq_sqrt h0.le
  have he : t*b=y := div_mul_cancel₀ _ hb.ne'
  apply Complex.ext
  · rw [circleMap_zero_re]
    change 1*Real.cos (π+2*Real.arctan t)=_
    rw [Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_two_mul, hc]
    simp only [Complex.div_re,Complex.sub_re,Complex.add_re,Complex.sub_im,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      Complex.normSq_apply,zero_mul,mul_zero,add_zero,zero_add,sub_zero,zero_sub,mul_one]
    field_simp
    nlinarith [show t^2*b^2=y^2 by rw [← mul_pow,he]]
  · rw [circleMap_zero_im]
    change 1*Real.sin (π+2*Real.arctan t)=_
    rw [Real.sin_add, Real.cos_pi, Real.sin_pi, Real.sin_two_mul, hc, hs]
    simp only [Complex.div_im,Complex.sub_re,Complex.add_re,Complex.sub_im,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      Complex.normSq_apply,zero_mul,mul_zero,add_zero,zero_add,sub_zero,zero_sub,mul_one]
    field_simp
    rw [hsq, ← he]
    ring

theorem wallAngle_inverse {b : ℝ} (hb : 0 < b) (y : ℝ) :
    circleMap 0 1 (wallAngle b y) ≠ 1 ∧ wallY b (wallAngle b y)=y := by
  let z := ((y:ℂ)-(b:ℂ)*I)/((y:ℂ)+(b:ℂ)*I)
  have hd : (y:ℂ)+(b:ℂ)*I ≠ 0 := by
    intro e
    have h := congrArg Complex.im e
    simp [Complex.mul_im] at h
    linarith
  have hn : z ≠ 1 := by
    intro h
    have h1 := congrArg Complex.im ((div_eq_iff hd).1 h)
    simp [Complex.mul_im] at h1
    linarith
  rw [angular_circle hb]
  refine ⟨hn, ?_⟩
  change (toHalf b (circleMap 0 1 (wallAngle b y))).re=y
  rw [angular_circle hb]
  change (toHalf b z).re=y
  suffices h : toHalf b z = (y:ℂ) by rw [h,Complex.ofReal_re]
  have hz : 1-z ≠ 0 := sub_ne_zero.mpr hn.symm
  unfold toHalf cay
  rw [mul_div_assoc', div_eq_iff hz]
  dsimp [z]
  field_simp
  ring_nf

theorem angle_transport {b : ℝ} (hb : 0 < b) (l r : ℝ) (f : ℝ → ℝ) :
    (∫ θ in wallAngle b l..wallAngle b r, f θ) =
      ∫ y in l..r, f (wallAngle b y)*(2*b/(b^2+y^2)) := by
  have deriv (x : ℝ) : HasDerivAt (wallAngle b) (2*b/(b^2+x^2)) x := by
    have h := (((Real.hasDerivAt_arctan (x/b)).comp x ((hasDerivAt_id x).div_const b)).const_mul 2).const_add π
    apply h.congr_deriv
    have hd : 0 < 1+(x/b)^2 := by positivity
    have hd2 : 0 < b^2+x^2 := by positivity
    field_simp
  symm
  apply intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
  · exact (continuous_iff_continuousAt.mpr fun x => (deriv x).continuousAt).continuousOn
  · exact fun x _ => deriv x
  · exact fun x _ => by positivity
/-- Both arcs of the unit circle in the physical slit inequality, still at a
finite cutoff. In particular the factor of two is fixed by Lebesgue substitution. -/
theorem symmetric_angle_transport {b R : ℝ} (hb : 0 < b)
    (f : ℝ → ℝ) (h : ∀ y, f (wallAngle b (-y))=f (wallAngle b y))
    (hi : IntervalIntegrable (fun y => f (wallAngle b y)*(2*b/(b^2+y^2))) volume 0 R) :
    (2*π)⁻¹ * (∫ θ in wallAngle b (-R)..wallAngle b R, f θ) =
      ∫ y in 0..R, f (wallAngle b y)*cauchy b y := by
  let P := fun y => f (wallAngle b y)*(2*b/(b^2+y^2))
  have he (y : ℝ) : P (-y) = P y := by simp [P,h]
  have left : IntervalIntegrable P volume (-R) 0 := by
    have hh := (IntervalIntegrable.iff_comp_neg (f:=P) (a:=0) (b:=R) (by finiteness)).mp hi
    simpa [he] using hh.symm
  rw [angle_transport hb]
  change _ * (∫ y in -R..R, P y) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals left hi]
  have hs : (∫ y in -R..0, P y) = ∫ y in 0..R, P y := by
    have heq := intervalIntegral.integral_comp_neg (a:=0) (b:=R) P
    simpa [he] using heq.symm
  rw [hs, ← two_mul, ← mul_assoc, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y _
  dsimp [P,cauchy]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end ModularTwelve
