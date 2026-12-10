import PlaneArea

/-!
# Area of one closed hemisphere in a stereographic chart

`∫_{|y| ≤ 1} 4/(1+|y|²)² dy = 2π`, by polar coordinates and the radial antiderivative
`-2/(1+r²)` on `(0, 1]`.
-/

namespace Treelabs.PlaneArea

open MeasureTheory Set

/-- The closed unit disc of a stereographic chart: one closed hemisphere. -/
def unitDisc : Set (Fin 2 → ℝ) := {y | y 0^2+y 1^2 ≤ 1}

theorem measurableSet_unitDisc : MeasurableSet unitDisc :=
  (isClosed_le (by fun_prop) continuous_const).measurableSet

/-- The radial antiderivative `-2/(1+r²)` of `r * (4/(1+r²)²)`. -/
private theorem disc_radial_hasDerivAt (r : ℝ) :
    HasDerivAt (fun r : ℝ => -2/(1+r^2)) (r*(4/(1+r^2)^2)) r := by
  have h0 : (1 + r^2) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun r : ℝ => 1 + r^2) (2*r) r := by
    simpa using ((hasDerivAt_id r).pow 2).const_add 1
  have h2 := (hasDerivAt_const r (-2 : ℝ)).div h1 h0
  convert h2 using 1
  field_simp
  ring

/-- The radial integral over `(0, 1]`. -/
private theorem disc_radial_integral :
    (∫ r in Ioc (0 : ℝ) 1, r*(4/(1+r^2)^2)) = 1 := by
  have hden : Continuous (fun r : ℝ => (1+r^2)^2) := by fun_prop
  have hcont : Continuous (fun r : ℝ => r*(4/(1+r^2)^2)) := by
    refine Continuous.mul continuous_id (Continuous.div continuous_const hden ?_)
    intro r
    have hne : (1 + r^2)^2 ≠ 0 := by positivity
    exact hne
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := fun r : ℝ => -2/(1+r^2)) (f' := fun r : ℝ => r*(4/(1+r^2)^2))
    (fun x _ => disc_radial_hasDerivAt x) (hcont.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one] at h
  rw [h]
  norm_num

/-- The disc integral on `ℝ × ℝ`. -/
private theorem prod_hemisphere :
    (∫ p : ℝ × ℝ, {q : ℝ × ℝ | q.1^2+q.2^2 ≤ 1}.indicator
      (fun q : ℝ × ℝ => 4/(1+(q.1^2+q.2^2))^2) p) = 2*Real.pi := by
  rw [← integral_comp_polarCoord_symm, polarCoord_target]
  have hcongr : EqOn
      (fun p : ℝ × ℝ => p.1 • {q : ℝ × ℝ | q.1^2+q.2^2 ≤ 1}.indicator
        (fun q : ℝ × ℝ => 4/(1+(q.1^2+q.2^2))^2) (polarCoord.symm p))
      ((Iic (1 : ℝ) ×ˢ (univ : Set ℝ)).indicator
        (fun p : ℝ × ℝ => (p.1*(4/(1+p.1^2)^2)) * (fun _ : ℝ => (1 : ℝ)) p.2))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
    intro p hp
    have hpos : 0 < p.1 := hp.1
    have h : (p.1 * Real.cos p.2)^2 + (p.1 * Real.sin p.2)^2 = p.1^2 := by
      have := Real.cos_sq_add_sin_sq p.2
      nlinarith [this]
    by_cases hr : p.1 ≤ 1
    · have hin : polarCoord.symm p ∈ {q : ℝ × ℝ | q.1^2+q.2^2 ≤ 1} := by
        show (p.1 * Real.cos p.2)^2 + (p.1 * Real.sin p.2)^2 ≤ 1
        rw [h]
        nlinarith
      have hin2 : p ∈ Iic (1 : ℝ) ×ˢ (univ : Set ℝ) := ⟨hr, mem_univ _⟩
      beta_reduce
      rw [indicator_of_mem hin, indicator_of_mem hin2]
      simp only [polarCoord_symm_apply, smul_eq_mul, mul_one, h]
    · have hin : polarCoord.symm p ∉ {q : ℝ × ℝ | q.1^2+q.2^2 ≤ 1} := by
        show ¬ ((p.1 * Real.cos p.2)^2 + (p.1 * Real.sin p.2)^2 ≤ 1)
        rw [h, not_le]
        nlinarith
      have hin2 : p ∉ Iic (1 : ℝ) ×ˢ (univ : Set ℝ) := fun hmem => hr hmem.1
      beta_reduce
      rw [indicator_of_notMem hin, indicator_of_notMem hin2, smul_zero]
  have hset : (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) ∩ (Iic (1 : ℝ) ×ˢ (univ : Set ℝ))
      = Ioc (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi := by
    rw [prod_inter_prod, inter_univ, Ioi_inter_Iic]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr,
    setIntegral_indicator (measurableSet_Iic.prod MeasurableSet.univ), hset,
    show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl,
    setIntegral_prod_mul (fun r : ℝ => r*(4/(1+r^2)^2)) (fun _ : ℝ => (1 : ℝ)),
    disc_radial_integral]
  simp only [integral_const, smul_eq_mul, mul_one]
  rw [Measure.real, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  ring

/-- Area of one closed hemisphere of the unit round sphere in a stereographic chart. -/
theorem hemisphere_area :
    (∫ y in unitDisc, 4/(1+(y 0^2+y 1^2))^2) = 2*Real.pi := by
  rw [← integral_indicator measurableSet_unitDisc, ← prod_hemisphere]
  exact (volume_preserving_finTwoArrow ℝ).integral_comp'
    (fun p : ℝ × ℝ => {q : ℝ × ℝ | q.1^2+q.2^2 ≤ 1}.indicator
      (fun q : ℝ × ℝ => 4/(1+(q.1^2+q.2^2))^2) p)

/-- The same with a constant density, used for the electric flux through a hemisphere. -/
theorem hemisphere_flux (c : ℝ) :
    (∫ y in unitDisc, c*(4/(1+(y 0^2+y 1^2))^2)) = c*(2*Real.pi) := by
  rw [integral_const_mul, hemisphere_area]

end Treelabs.PlaneArea
