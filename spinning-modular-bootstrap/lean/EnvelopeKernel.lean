import WitnessProduct
import SiteDiscrepancy

namespace ModularTwelve
open Real Set

/-- The translated real factor for one detuned conjugate pair. -/
noncomputable def translatedFactor (s δ : ℝ) : ℝ :=
  (cosh (π*s)-cos (π*δ))/(cosh (π*s)+cos (π*δ))

theorem site_pair_factorization (x y δ : ℝ) :
    sitePair x y δ = translatedFactor (x-y) δ * translatedFactor (x+y) δ := by
  simp only [translatedFactor,sitePair,div_mul_div_comm, mul_sub π x y, mul_add π x y,cosh_sub,cosh_add]
  congr 1 <;>
    nlinarith only [cosh_sq_sub_sinh_sq (π*x), cosh_sq_sub_sinh_sq (π*y),
      sin_sq_add_cos_sq (π*δ), congrArg (· * sinh (π*y)^2) (cosh_sq_sub_sinh_sq (π*x)),
      congrArg (· * cos (π*δ)^2) (cosh_sq_sub_sinh_sq (π*y)),
      congrArg (· * sinh (π*y)^2) (sin_sq_add_cos_sq (π*δ)),
      congrArg (· * cosh (π*x)^2) (cosh_sq_sub_sinh_sq (π*y))]

theorem translated_factor_bounds (s δ : ℝ) (hc : 0 ≤ cos (π*δ)) :
    0 ≤ translatedFactor s δ ∧ translatedFactor s δ ≤ 1 := by
  have hp := add_pos_of_pos_of_nonneg (cosh_pos (π*s)) hc
  unfold translatedFactor
  exact ⟨div_nonneg (sub_nonneg.mpr ((cos_le_one _).trans (one_le_cosh _))) hp.le,
    (div_le_one hp).2 (by linarith)⟩

theorem site_pair_le_translated (x y δ : ℝ) (hc : 0 ≤ cos (π*δ)) :
    sitePair x y δ ≤ translatedFactor (x-y) δ := by
  rw [site_pair_factorization]
  exact mul_le_of_le_one_right (translated_factor_bounds _ _ hc).1
    (translated_factor_bounds _ _ hc).2

/-- In units of the local density, the location error of the true quantiles
grows at most quadratically in displacement, divided by the observation point. -/
theorem count_coordinate_error {x y : ℝ} (hx : spinEdge ≤ x) (hy : spinEdge ≤ y) :
    |(3/2:ℝ)*(spinCount y-spinCount x)-x*(y-x)| ≤
      (spinEdge+|y-x|)*|y-x| := by
  have ep : 0 ≤ spinEdge := (half_pos critical_slit_value.1).le
  rcases le_total x y with hp|hp
  · have D := site_interval_density hx hp
    rw [abs_of_nonneg (sub_nonneg.mpr hp),abs_le]
    constructor <;> nlinarith only [D.1,D.2,sq_nonneg (y-x),mul_nonneg ep (sub_nonneg.mpr hp)]
  · have D := site_interval_density hy hp
    rw [abs_of_nonpos (sub_nonpos.mpr hp),abs_le]
    constructor <;> nlinarith only [D.1,D.2,sq_nonneg (x-y),mul_nonneg ep (sub_nonneg.mpr hp)]

end ModularTwelve
