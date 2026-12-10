import TubeGeometry
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace ModularTwelve
open Real Complex MeasureTheory Set Filter
open scoped Topology

/-- Horizontal Fourier contour translation. The physical decay envelope makes both
vertical sides tend to zero without a boundary regularity hypothesis. -/
theorem horizontal_shift {F : ℂ → ℂ} {b M h : ℝ} (bp : 0<b) (_mp : 0≤M)
    (hh : 0≤h) (hh1 : h<1/2) (hd : DifferentiableOn ℂ F {z : ℂ | |z.im|<1/2})
    (en : ∀ x : ℝ,∀ y∈Icc 0 h,‖F ((x:ℂ)+(y:ℂ)*I)‖≤M*Real.exp (-b*|x|)) :
    (∫ x : ℝ,F (x:ℂ))=∫ x : ℝ,F ((x:ℂ)+(h:ℂ)*I) := by
  let V (x : ℝ) := ∫ y in (0:ℝ)..h,F ((x:ℂ)+(y:ℂ)*I)
  have bound (x : ℝ) : ‖V x‖≤(M*h)*Real.exp (-b*|x|) := by
    have B := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=h)
      (f:=fun y : ℝ => F ((x:ℂ)+(y:ℂ)*I)) (C:=M*Real.exp (-b*|x|))
      (fun y hy => en x y (by simpa only [uIcc_of_le hh] using uIoc_subset_uIcc hy))
    rw [sub_zero,abs_of_nonneg hh] at B
    exact B.trans_eq (by ring)
  have row (y : ℝ) (hy : y∈Icc 0 h) : Integrable (fun x : ℝ => F ((x:ℂ)+(y:ℂ)*I)) := by
    have c := hd.continuousOn.comp_continuous (show Continuous (fun x : ℝ => (x:ℂ)+(y:ℂ)*I) by fun_prop)
      (fun x => by change |((x:ℂ)+(y:ℂ)*I).im|<1/2; simpa [abs_of_nonneg hy.1] using hy.2.trans_lt hh1)
    exact ((exp_abs_integrable bp).const_mul M).mono' c.aestronglyMeasurable (ae_of_all _ (fun x => en x y hy))
  have pos := row h ⟨hh,le_rfl⟩
  have zero : Integrable (fun x : ℝ => F (x:ℂ)) := by simpa using row 0 ⟨le_rfl,hh⟩
  have vt (s : ℝ → ℝ) (he : ∀ᶠ R : ℝ in atTop,|s R|=R) : Tendsto (fun R => V (s R)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) (g:=fun R : ℝ => (M*h)*Real.exp (-(b*R)))
    · filter_upwards [he] with R hr
      simpa only [hr,neg_mul] using bound (s R)
    · have t := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop bp))).const_mul (M*h)
      simpa only [mul_zero,Function.comp_def,id_eq] using t
  have hvr := vt id (by filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR; exact abs_of_nonneg hR)
  have hvl := vt (fun x => -x) (by filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR; rw [abs_neg,abs_of_nonneg hR])
  have bot := intervalIntegral_tendsto_integral zero tendsto_neg_atTop_atBot tendsto_id
  have top := intervalIntegral_tendsto_integral pos tendsto_neg_atTop_atBot tendsto_id
  have wall (R : ℝ) :
      (∫ x in -R..R,F (x:ℂ))-(∫ x in -R..R,F ((x:ℂ)+(h:ℂ)*I))+I*V R-I*V (-R)=0 := by
    have H := integral_boundary_rect_eq_zero_of_differentiableOn F (-(R:ℂ)) ((R:ℂ)+(h:ℂ)*I) (hd.mono ?_)
    · simpa [V,smul_eq_mul] using H
    intro z hz
    have hi := hz.2
    change |z.im|<1/2
    simp only [Complex.neg_im,Complex.ofReal_im,neg_zero,Complex.add_im,Complex.mul_I_im,Complex.ofReal_re,
      zero_add,uIcc_of_le hh] at hi
    rw [abs_of_nonneg hi.1]; exact hi.2.trans_lt hh1
  have H : Tendsto (fun _ : ℝ => (0:ℂ)) atTop (𝓝 _) := (((bot.sub top).add (hvr.const_mul I)).sub (hvl.const_mul I)).congr (fun R => wall R)
  have eq := tendsto_nhds_unique H tendsto_const_nhds
  exact sub_eq_zero.mp (by simpa using eq)

end ModularTwelve

