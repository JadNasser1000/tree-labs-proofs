import FactoredExtension
import CardyPlane

namespace ModularTwelve
open Real Set Filter MeasureTheory

noncomputable def realCosIntegrand (A : ℝ) (f : ℝ × ℝ → ℝ) (x p : ℝ × ℝ) :=
  (f p : ℂ)*Complex.cos (((A*p.1:ℝ):ℂ)*(x.1:ℂ))*Complex.cos (((A*p.2:ℝ):ℂ)*(x.2:ℂ))

theorem real_cos_integrable {A ε : ℝ} (hA : 0≤A) (hε : 0≤ε) {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    (hi : Integrable (fun p => |f p| * exp ((A+ε)*(p.1+p.2))) quadrantVolume) (x : ℝ × ℝ) :
    Integrable (realCosIntegrand A f x) quadrantVolume := by
  apply hi.mono' (by apply Measurable.aestronglyMeasurable; unfold realCosIntegrand; fun_prop)
  filter_upwards [quadrant_ae_nonneg] with p hp
  have cs (t u : ℝ) : ‖Complex.cos (((A*t:ℝ):ℂ)*(u:ℂ))‖≤1 := by
    rw [←Complex.ofReal_mul,←Complex.ofReal_cos,Complex.norm_real,Real.norm_eq_abs]
    exact abs_cos_le_one _
  unfold realCosIntegrand
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
  have h := mul_le_mul (cs p.1 x.1) (cs p.2 x.2) (norm_nonneg _) zero_le_one
  exact mul_le_mul_of_nonneg_left (h.trans ((one_mul (1:ℝ)).le.trans (Real.one_le_exp
    (mul_nonneg (add_nonneg hA hε) (add_nonneg hp.1 hp.2))))) (abs_nonneg _)

theorem factor_real {α : ℝ} (ha : 0<α) (t x : ℝ) :
    factoredCos α t (x:ℂ) = Complex.cos (((4*π*α*t:ℝ):ℂ)*(x:ℂ)) -
      Complex.cos (((4*π*α*t:ℝ):ℂ)*(shiftedRadius α 1 x:ℂ)) := by
  have sq : (shiftedRadius α 1 x)^2 = x^2+1/α := Real.sq_sqrt (by positivity)
  have ec := congrArg Complex.ofReal sq
  push_cast at ec
  unfold factoredCos
  simp only [Complex.ofReal_div,Complex.ofReal_one]
  rw [←ec,rootCos_square]

theorem factored_real_identity {α ε : ℝ} (ha : 0<α) (hε : 0≤ε)
    {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    (hi : Integrable (fun p => |f p| * exp ((4*π*α+ε)*(p.1+p.2))) quadrantVolume)
    (eig : ∀ x : ℝ × ℝ, fourierContinuation (4*π*α) f ((x.1:ℂ),(x.2:ℂ))=(f x:ℂ)) (x : ℝ × ℝ) :
    factoredExtension α f ((x.1:ℂ),(x.2:ℂ))=(mixedDifference α f x:ℂ) := by
  let A := 4*π*α
  let u := (shiftedRadius α 1 x.1,x.2)
  let v := (x.1,shiftedRadius α 1 x.2)
  let w := coordinateShift α 1 1 x
  let K := realCosIntegrand A f
  let C : ℂ := -((2*A/π:ℝ):ℂ)
  have ii (p : ℝ × ℝ) : Integrable (K p) quadrantVolume := real_cos_integrable (A:=4*π*α) (by positivity) hε hf hi p
  have eq (p : ℝ × ℝ) : C*(∫ t,K p t ∂quadrantVolume)=(f p:ℂ) := eig p
  have e : (∫ t, factoredIntegrand α f ((x.1:ℂ),(x.2:ℂ)) t ∂quadrantVolume) =
      (∫ t,K x t ∂quadrantVolume)-(∫ t,K u t ∂quadrantVolume)-
      (∫ t,K v t ∂quadrantVolume)+(∫ t,K w t ∂quadrantVolume) := by
    have su : Integrable (fun t => K x t - K u t) quadrantVolume := (ii x).sub (ii u)
    have sv : Integrable (fun t => K x t - K u t - K v t) quadrantVolume := su.sub (ii v)
    rw [←integral_sub (ii x) (ii u),←integral_sub su (ii v),←integral_add sv (ii w)]
    apply integral_congr_ae
    filter_upwards with t
    dsimp [K,A,realCosIntegrand,factoredIntegrand,u,v,w,coordinateShift]
    simp only [factor_real ha]
    ring
  change C*_=(mixedDifference α f x:ℂ)
  rw [e,mul_add,mul_sub,mul_sub,eq,eq,eq,eq]
  simp [mixedDifference,u,v,w]

end ModularTwelve
