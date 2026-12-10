import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Area of the unit round sphere in a stereographic chart

`∫_{ℝ²} 4/(1+|y|²)² dy = 4π`, by polar coordinates and the radial antiderivative
`-2/(1+r²)`.
-/

namespace Treelabs.PlaneArea

open MeasureTheory Set Filter Topology

/-- The radial antiderivative `-2/(1+r²)` of `r * (4/(1+r²)²)`. -/
private theorem radial_hasDerivAt (r : ℝ) :
    HasDerivAt (fun r : ℝ => -2/(1+r^2)) (r*(4/(1+r^2)^2)) r := by
  have h0 : (1 + r^2) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun r : ℝ => 1 + r^2) (2*r) r := by
    simpa using ((hasDerivAt_id r).pow 2).const_add 1
  have h2 := (hasDerivAt_const r (-2 : ℝ)).div h1 h0
  convert h2 using 1
  field_simp
  ring

private theorem radial_tendsto :
    Tendsto (fun r : ℝ => -2/(1+r^2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ => 1 + r^2) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
  have h2 := h1.inv_tendsto_atTop.const_mul (-2 : ℝ)
  rw [mul_zero] at h2
  exact h2.congr (fun r => by simp [div_eq_mul_inv])

/-- The radial integral. -/
private theorem radial_integral :
    (∫ r in Ioi (0 : ℝ), r*(4/(1+r^2)^2)) = 2 := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0 : ℝ))
    (g := fun r : ℝ => -2/(1+r^2)) (g' := fun r : ℝ => r*(4/(1+r^2)^2))
    (fun x _ => radial_hasDerivAt x)
    (fun x hx => mul_nonneg (le_of_lt hx) (by positivity)) radial_tendsto
  rw [h]
  norm_num

/-- The plane integral on `ℝ × ℝ`. -/
private theorem prod_area :
    (∫ p : ℝ × ℝ, 4/(1+(p.1^2+p.2^2))^2) = 4*Real.pi := by
  rw [← integral_comp_polarCoord_symm, polarCoord_target]
  have hcongr : ∀ p : ℝ × ℝ,
      p.1 • (4/(1+(((polarCoord.symm p).1)^2+((polarCoord.symm p).2)^2))^2)
        = (p.1*(4/(1+p.1^2)^2)) * (fun _ : ℝ => (1 : ℝ)) p.2 := by
    intro p
    have h : (p.1 * Real.cos p.2)^2 + (p.1 * Real.sin p.2)^2 = p.1^2 := by
      have := Real.cos_sq_add_sin_sq p.2
      nlinarith [this]
    simp only [polarCoord_symm_apply, smul_eq_mul, mul_one, h]
  simp_rw [hcongr]
  rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl,
    setIntegral_prod_mul (fun r : ℝ => r*(4/(1+r^2)^2)) (fun _ : ℝ => (1 : ℝ)),
    radial_integral]
  simp only [integral_const, smul_eq_mul, mul_one]
  rw [Measure.real, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  ring

/-- Area of the unit round sphere in a stereographic chart. -/
theorem round_area :
    (∫ y : Fin 2 → ℝ, 4/(1+(y 0^2+y 1^2))^2) = 4*Real.pi := by
  rw [← prod_area]
  exact (volume_preserving_finTwoArrow ℝ).integral_comp'
    (fun p : ℝ × ℝ => 4/(1+(p.1^2+p.2^2))^2)

theorem round_area_integrable :
    MeasureTheory.Integrable (fun y : Fin 2 → ℝ => 4/(1+(y 0^2+y 1^2))^2) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [round_area]
  positivity

/-- The same with a constant density, used for the electric flux. -/
theorem round_flux (c : ℝ) :
    (∫ y : Fin 2 → ℝ, c*(4/(1+(y 0^2+y 1^2))^2)) = c*(4*Real.pi) := by
  rw [integral_const_mul, round_area]

end Treelabs.PlaneArea
