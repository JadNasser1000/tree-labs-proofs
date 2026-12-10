module
public import KerrNewmanAdSMOTS.ArcLength
public import KerrNewmanAdSMOTS.RegularMetric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
/-! A regular meridian built from polar metric coefficients. Height is
z = -cos θ. Horizontal speed is v(z), and the norm of the generator is
sin θ h(z). Its two endpoint slopes and continuous meridional curvature
are consequences of these coefficients. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS
open Set Real MeasureTheory Meridian
open scoped ContDiff Topology

/-- Only values on [-1,1] enter the metric. Positive smooth extensions
of h and v are used to define the inverse height coordinate on all of ℝ. -/
structure PolarMetric where
  h : ℝ → ℝ
  v : ℝ → ℝ
  h_smooth : ContDiff ℝ 2 h
  v_smooth : ContDiff ℝ 2 v
  h_lower : ∃ ε, 0 < ε ∧ ∀ t, ε ≤ h t
  v_lower : ∃ ε, 0 < ε ∧ ∀ t, ε ≤ v t
  south : h (-1)=v (-1)
  north : h 1=v 1

namespace PolarMetric
variable (P : PolarMetric)
def z (t : ℝ) := -cos t
def lineClock : ArcLength.Clock := {
  speed := fun t => P.v (z t)
  smooth := P.v_smooth.comp contDiff_cos.neg
  lower := by obtain ⟨c,hc,h⟩ := P.v_lower; exact ⟨c,hc,fun t => h (z t)⟩ }
def areaClock : ArcLength.Clock := {
  speed := fun t => P.h t * P.v t
  smooth := P.h_smooth.mul P.v_smooth
  lower := by
    obtain ⟨c,hc,h⟩ := P.h_lower
    obtain ⟨d,hd,k⟩ := P.v_lower
    exact ⟨c*d,mul_pos hc hd,fun t => mul_le_mul (h t) (k t) hd.le (hc.trans_le (h t)).le⟩ }

theorem h_pos (t : ℝ) : 0 < P.h t := by obtain ⟨_,hc,h⟩ := P.h_lower; exact hc.trans_le (h t)
theorem v_pos (t : ℝ) : 0 < P.v t := by obtain ⟨_,hc,h⟩ := P.v_lower; exact hc.trans_le (h t)

def length := P.lineClock.arc π
def radiusSq := (P.areaClock.arc 1 - P.areaClock.arc (-1))/2
def angle (s : ℝ) := P.lineClock.chart.symm s
def height (s : ℝ) := z (P.angle s)
def radius (s : ℝ) := sin (P.angle s) * P.h (P.height s)

theorem length_pos : 0 < P.length := by
  have h := P.lineClock.mono Real.pi_pos
  simpa [length,ArcLength.Clock.arc] using h

theorem radiusSq_pos : 0 < P.radiusSq :=
  div_pos (sub_pos.mpr (P.areaClock.mono (by norm_num : (-1:ℝ)<1))) (by norm_num)

theorem ends : P.angle 0 = 0 ∧ P.angle P.length = π := by
  have eq : P.lineClock.chart 0=0 := by simp [ArcLength.Clock.chart_apply,ArcLength.Clock.arc]
  exact ⟨(P.lineClock.chart.symm_apply_eq.mpr eq.symm),P.lineClock.chart.symm_apply_apply π⟩

theorem angle_inside {s : ℝ} (hs : s ∈ Ioo (0:ℝ) P.length) : P.angle s ∈ Ioo (0:ℝ) π := by
  have he : P.lineClock.arc (P.angle s) = s := P.lineClock.chart.apply_symm_apply s
  have hz : P.lineClock.arc 0=0 := by simp [ArcLength.Clock.arc]
  exact ⟨P.lineClock.mono.lt_iff_lt.mp (by rw [he,hz]; exact hs.1),P.lineClock.mono.lt_iff_lt.mp (by rw [he]; exact hs.2)⟩

theorem angle_deriv (s : ℝ) : HasDerivAt P.angle (P.v (P.height s))⁻¹ s :=
  P.lineClock.inv_deriv s

theorem height_deriv (s : ℝ) : HasDerivAt P.height
    (sin (P.angle s) / P.v (P.height s)) s := by
  change HasDerivAt (fun x : ℝ => -cos (P.angle x)) _ s
  simpa only [height,z,Pi.neg_apply,Function.comp_def,neg_neg,div_eq_mul_inv] using
    ((Real.hasDerivAt_cos (P.angle s)).neg.comp s (P.angle_deriv s))

def slopeAt (t : ℝ) := (-t*P.h t + (1-t^2)*deriv P.h t)/P.v t
theorem slope_smooth : ContDiff ℝ 1 P.slopeAt := by
  unfold slopeAt
  exact (((contDiff_id.neg.mul (P.h_smooth.of_le (by decide : (1:ℕ∞ω) ≤ 2))).add ((contDiff_const.sub (contDiff_id.pow 2)).mul
    (show ContDiff ℝ 1 (deriv P.h) from P.h_smooth.deriv')))).div (P.v_smooth.of_le (by decide : (1:ℕ∞ω) ≤ 2)) (fun t => (P.v_pos t).ne')

theorem radius_deriv (s : ℝ) : HasDerivAt P.radius (P.slopeAt (P.height s)) s := by
  have ht := P.angle_deriv s
  have hh := ((P.h_smooth.differentiable (by simp) _).hasDerivAt).comp s (P.height_deriv s)
  have hs := ((Real.hasDerivAt_sin _).comp s ht).mul hh
  convert hs using 1
  · rfl
  · unfold slopeAt
    have hz : P.height s = -cos (P.angle s) := rfl
    have vne := (P.v_pos (P.height s)).ne'
    have trig : 1-(P.height s)^2=sin (P.angle s)^2 := by
      rw [hz]; nlinarith only [Real.sin_sq_add_cos_sq (P.angle s)]
    simp only [Function.comp_apply,trig]
    field_simp
    rw [hz]; ring

theorem slope_deriv (s : ℝ) : HasDerivAt (fun t => P.slopeAt (P.height t))
    (deriv P.slopeAt (P.height s)*sin (P.angle s)/P.v (P.height s)) s := by
  convert ((P.slope_smooth.differentiable (by simp) _).hasDerivAt).comp s (P.height_deriv s) using 1
  · rfl
  · ring

def gauss (s : ℝ) := -deriv P.slopeAt (P.height s) / (P.v (P.height s)*P.h (P.height s))

theorem height_smooth : ContDiff ℝ 2 P.height := contDiff_cos.neg.comp P.lineClock.inv_smooth

theorem area_integral (s : ℝ) : ∫ t in (0:ℝ)..s, P.radius t =
    P.areaClock.arc (P.height s) - P.areaClock.arc (-1) := by
  have ht (t : ℝ) : HasDerivAt (fun u => P.areaClock.arc (P.height u)) (P.radius t) t := by
    have h := (P.areaClock.arc_deriv _).comp t (P.height_deriv t)
    convert h using 1
    · rfl
    · change sin (P.angle t)*P.h (P.height t) = (P.h (P.height t)*P.v (P.height t))*_
      field_simp [(P.v_pos _).ne']
  have h0 : P.height 0 = -1 := by simp [height,z,P.ends.1]
  rw [← h0]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ht t)
    ((continuous_iff_continuousAt.mpr (fun t => (P.radius_deriv t).continuousAt)).intervalIntegrable _ _)

def curved : CurvedMeridian where
  length := P.length
  r2 := P.radiusSq
  ρ := P.radius
  slope := fun s => P.slopeAt (P.height s)
  length_pos := P.length_pos
  radius_pos := P.radiusSq_pos
  pos s hs := mul_pos (Real.sin_pos_of_pos_of_lt_pi (P.angle_inside hs).1 (P.angle_inside hs).2) (P.h_pos _)
  area := by rw [P.area_integral]; simp [radiusSq,height,z,P.ends.2]; ring
  deriv := P.radius_deriv
  continuousSlope := P.slope_smooth.continuous.comp P.height_smooth.continuous
  south := by simp [radius,P.ends.1]
  north := by simp [radius,P.ends.2]
  southSlope := by simp [slopeAt,height,z,P.ends.1,P.south,(P.v_pos (-1)).ne']
  northSlope := by simp [slopeAt,height,z,P.ends.2,P.north,(P.v_pos 1).ne']
  K := P.gauss
  continuousK := by
    apply Continuous.div
    · exact ((P.slope_smooth.continuous_deriv (by decide)).comp P.height_smooth.continuous).neg
    · exact (P.v_smooth.mul P.h_smooth).continuous.comp P.height_smooth.continuous
    · intro s; exact mul_ne_zero (P.v_pos _).ne' (P.h_pos _).ne'
  jacobi s _ := by
    convert P.slope_deriv s using 1
    unfold gauss radius; field_simp [(P.h_pos _).ne',(P.v_pos _).ne']

/-- Height as a smooth function of normalized area, through both poles. -/
def heightOfArea (x : ℝ) := P.areaClock.chart.symm (P.areaClock.arc (-1)+(x+1)*P.radiusSq)
theorem heightOfArea_smooth : ContDiff ℝ 2 P.heightOfArea :=
  P.areaClock.inv_smooth.comp (contDiff_const.add ((contDiff_id.add contDiff_const).mul contDiff_const))

theorem heightOfArea_coord (s : ℝ) : P.heightOfArea (coord P.radius P.radiusSq s) = P.height s := by
  unfold heightOfArea coord
  apply P.areaClock.chart.symm_apply_eq.mpr
  rw [P.area_integral,ArcLength.Clock.chart_apply]
  field_simp [P.radiusSq_pos.ne']; ring

end PolarMetric
end KerrNewmanAdSMOTS
