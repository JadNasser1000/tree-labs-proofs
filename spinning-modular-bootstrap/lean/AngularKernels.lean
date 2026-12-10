import KernelBound
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

namespace ModularTwelve
open Real MeasureTheory Set

/-- The order-zero modified Bessel kernel in its circular-integral normalization. -/
noncomputable def radialI (x : ℝ) :=
  (∫ θ in (0:ℝ)..2*π, exp (x*cos θ))/(2*π)

/-- The ordinary order-zero Bessel kernel at complex momentum. -/
noncomputable def radialJ (z : ℂ) :=
  (∫ θ in (0:ℝ)..2*π,Complex.cos (z*(cos θ:ℂ)))/((2*π:ℝ):ℂ)

private theorem rotation_average {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : ℝ → E) (a b : ℝ) :
    (∫ θ in (0:ℝ)..2*π,G (a*cos θ+b*sin θ)) =
      ∫ θ in (0:ℝ)..2*π,G (√(a^2+b^2)*cos θ) := by
  let z : ℂ := ⟨a,b⟩
  have zn : ‖z‖=√(a^2+b^2) := by rw [Complex.norm_def]; simp [Complex.normSq_apply,z,pow_two]
  by_cases h : z=0
  · have ha := congrArg Complex.re h
    have hb := congrArg Complex.im h
    simp only [z,Complex.zero_re,Complex.zero_im] at ha hb
    simp [ha,hb]
  have hn : ‖z‖≠0 := (norm_pos_iff.mpr h).ne'
  have eq (θ : ℝ) : a*cos θ+b*sin θ = ‖z‖*cos (θ-z.arg) := by
    rw [cos_sub,Complex.cos_arg h,Complex.sin_arg]
    change _ = ‖z‖*(cos θ*(a/‖z‖)+sin θ*(b/‖z‖))
    field_simp
  let F := fun θ => G (‖z‖*cos θ)
  have per : Function.Periodic F (2*π) := fun θ => by simp [F,Real.cos_add_two_pi]
  simp_rw [eq]
  rw [←zn]
  change (∫ θ in (0:ℝ)..2*π,F (θ-z.arg))=∫ θ in (0:ℝ)..2*π,F θ
  rw [intervalIntegral.integral_comp_sub_right]
  simpa only [zero_sub,zero_add,sub_eq_add_neg,add_comm (2*π) (-z.arg)] using per.intervalIntegral_add_eq (-z.arg) 0

theorem angular_exponential (a b : ℝ) :
    (∫ θ in (0:ℝ)..2*π, exp (a*cos θ+b*sin θ))/(2*π) = radialI (√(a^2+b^2)) :=
  congrArg (·/(2*π)) (rotation_average exp a b)

theorem angular_chiral_product (a b : ℝ) :
    (∫ θ in (0:ℝ)..2*π,cosh (a*cos θ)*cosh (b*sin θ))/(2*π) = radialI (√(a^2+b^2)) := by
  let E := fun a b θ => exp (a*cos θ+b*sin θ)
  have ii (a b : ℝ) : IntervalIntegrable (E a b) volume 0 (2*π) :=
    (show Continuous (E a b) by dsimp [E]; fun_prop).intervalIntegrable _ _
  have eq (θ : ℝ) : cosh (a*cos θ)*cosh (b*sin θ) =
      (E a b θ+E (-a) b θ+E a (-b) θ+E (-a) (-b) θ)/4 := by
    simp only [E,Real.exp_add,neg_mul,Real.cosh_eq]; ring
  simp_rw [eq]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_add (((ii a b).add (ii (-a) b)).add (ii a (-b))) (ii (-a) (-b)),
    intervalIntegral.integral_add ((ii a b).add (ii (-a) b)) (ii a (-b)),intervalIntegral.integral_add (ii a b) (ii (-a) b)]
  have vals (u v : ℝ) : (∫ θ in (0:ℝ)..2*π,E u v θ)=radialI (√(u^2+v^2))*(2*π) := (div_eq_iff (by positivity)).1 (angular_exponential u v)
  simp only [vals,neg_sq]
  field_simp; ring

theorem radial_i_bounds {x : ℝ} (hx : 0≤x) : 0<radialI x ∧ radialI x≤exp x := by
  let h := fun θ => exp (x*cos θ)
  have ii : IntervalIntegrable h volume 0 (2*π) := (show Continuous h by dsimp [h]; fun_prop).intervalIntegrable 0 (2*π)
  have pp : (0:ℝ)<2*π := by positivity
  have lo := intervalIntegral.integral_mono_on (μ:=volume) pp.le (intervalIntegrable_const (c:=exp (-x))) ii
    (fun θ _ => Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) hx]))
  have up := intervalIntegral.integral_mono_on (μ:=volume) pp.le ii (intervalIntegrable_const (c:=exp x))
    (fun θ _ => Real.exp_le_exp.mpr (mul_le_of_le_one_right hx (cos_le_one θ)))
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at lo up
  exact ⟨div_pos (lt_of_lt_of_le (mul_pos pp (exp_pos _)) lo) pp,(div_le_iff₀ pp).2 (by dsimp [h] at up; linarith only [up,mul_comm (2*π) (exp x)])⟩

theorem radial_j_strip {R : ℝ} (hR : 0≤R) {z : ℂ} (hz : |z.im|≤1) :
    ‖radialJ ((R:ℂ)*z)‖ ≤ radialI R := by
  have pp : (0:ℝ)<2*π := by positivity
  let h := fun θ : ℝ => Complex.cos (((R:ℂ)*z)*(cos θ:ℂ))
  have c : Continuous h := by dsimp [h]; fun_prop
  have hcos (θ : ℝ) : ‖h θ‖≤cosh (R*cos θ) := by
    apply (cosine_norm_bound _).trans (cosh_le_cosh.2 _)
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,add_zero,zero_add,abs_mul]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) hz) (abs_nonneg _)
  have H := (intervalIntegral.norm_integral_le_integral_norm pp.le (f:=h)).trans
    (intervalIntegral.integral_mono_on (μ:=volume) pp.le (c.norm.intervalIntegrable _ _)
      ((show Continuous (fun θ : ℝ => cosh (R*cos θ)) by fun_prop).intervalIntegrable _ _) (fun θ _ => hcos θ))
  have eq := angular_chiral_product R 0
  simp only [zero_mul,Real.cosh_zero,mul_one,zero_pow (by decide : 2≠0),add_zero,Real.sqrt_sq hR] at eq
  unfold radialJ
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pp,←eq]
  exact div_le_div_of_nonneg_right H pp.le

end ModularTwelve
