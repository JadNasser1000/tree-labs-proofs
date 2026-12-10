module
public import KerrNewmanAdSMOTS.Profile
/-! A C² area-profile extension on the real line. Its values and pole
derivatives are derived by integration from the regular meridian and its
continuous meridional Gaussian curvature. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.Meridian
open Set Real MeasureTheory
structure CurvedMeridian extends RegularMeridian where
  K : ℝ → ℝ
  continuousK : Continuous K
  jacobi : ∀ s ∈ Ioo (0:ℝ) length, HasDerivAt slope (-(K s)*ρ s) s

namespace CurvedMeridian
variable (D : CurvedMeridian)
def dd (x : ℝ) := -2*D.r2*D.K (D.arc x)
def first (x : ℝ) := 2 + ∫ t in (-1:ℝ)..x, D.dd t
def angular (x : ℝ) := ∫ t in (-1:ℝ)..x, D.first t

theorem dd_cont : Continuous D.dd := continuous_const.mul (D.continuousK.comp D.arc_cont)

theorem first_deriv (x : ℝ) : HasDerivAt D.first (D.dd x) x :=
  ((D.dd_cont.integral_hasStrictDerivAt (-1) x).hasDerivAt).const_add 2

theorem angular_deriv (x : ℝ) : HasDerivAt D.angular (D.first x) x :=
  ((continuous_iff_continuousAt.mpr fun t => (D.first_deriv t).continuousAt).integral_hasStrictDerivAt (-1) x).hasDerivAt

theorem first_value {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) : D.first x = 2*D.slope (D.arc x) := by
  have cf : Continuous (fun t => 2*D.slope (D.arc t)) := continuous_const.mul (D.continuousSlope.comp D.arc_cont)
  have h (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) x) : HasDerivAt (fun u => 2*D.slope (D.arc u)) (D.dd t) t := by
    have ht' : t ∈ Ioo (-1:ℝ) 1 := ⟨ht.1,ht.2.trans_le hx.2⟩
    have ds := (((D.jacobi _ (D.arc_inside ht')).comp t (D.arc_derivative ht')).const_mul 2)
    have hr := D.radius_pos
    have hp := D.pos _ (D.arc_inside ht')
    convert ds using 1
    · rfl
    · unfold dd; field_simp
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 cf.continuousOn h (D.dd_cont.intervalIntegrable _ _)
  simp only [first,ft,D.arc_ends.1,D.southSlope,mul_one]; ring

theorem angular_value {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) : D.angular x = D.profile x := by
  have cf : Continuous D.profile := ((D.toRegularMeridian.cont.comp D.arc_cont).pow 2).div_const _
  have h (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) x) : HasDerivAt D.profile (D.first t) t := by
    have ht' : t ∈ Ioo (-1:ℝ) 1 := ⟨ht.1,ht.2.trans_le hx.2⟩
    rw [D.first_value (Ioo_subset_Icc_self ht')]; exact (D.profile_interior ht').2
  have cd : Continuous D.first := continuous_iff_continuousAt.mpr fun t => (D.first_deriv t).continuousAt
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 cf.continuousOn h
    (cd.intervalIntegrable _ _)).trans (by simp [D.pole_data.1])

structure CanonicalMetricFacts : Prop where
  positive : ∀ x ∈ Ioo (-1:ℝ) 1, 0 < D.angular x
  southValue : D.angular (-1) = 0
  northValue : D.angular 1 = 0
  southSlope : D.first (-1) = 2
  northSlope : D.first 1 = -2
  derivative : ∀ x, HasDerivAt D.angular (D.first x) x
  second : ∀ x, HasDerivAt D.first (D.dd x) x
  continuousSecond : Continuous D.dd
  curvature : ∀ x, D.K (D.arc x) = -D.dd x/(2*D.r2)

/-- All of the regularity, positivity and boundary conditions on f appearing
in ReducedData follow from a regular meridian with continuous curvature. -/
theorem canonical_metric : CanonicalMetricFacts D := by
  have l : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have r : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
  refine ⟨fun x hx => (D.angular_value (Ioo_subset_Icc_self hx)).symm ▸ (D.profile_interior hx).1,
    (D.angular_value l).trans D.pole_data.1,(D.angular_value r).trans D.pole_data.2.1,
    ?_,?_,D.angular_deriv,D.first_deriv,D.dd_cont,?_⟩
  · simp [D.first_value l,D.arc_ends.1,D.southSlope]
  · simp [D.first_value r,D.arc_ends.2,D.northSlope]
  · intro x; have hr := D.radius_pos; unfold dd; field_simp

end CurvedMeridian
end KerrNewmanAdSMOTS.Meridian
