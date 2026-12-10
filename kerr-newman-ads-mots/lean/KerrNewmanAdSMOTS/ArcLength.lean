module
public import KerrNewmanAdSMOTS.RadialSmooth
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
/-! Global arclength reparametrization for a smooth positive, bounded-below
speed. A positive continuous speed on a compact orbit interval has such a
bound when pulled back along the periodic polar angle. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.ArcLength
open Set MeasureTheory Real
open scoped ContDiff Topology
structure Clock where
  speed : ℝ → ℝ
  smooth : ContDiff ℝ 2 speed
  lower : ∃ ε : ℝ, 0 < ε ∧ ∀ t, ε ≤ speed t

namespace Clock
variable (C : Clock)
def arc (t : ℝ) := ∫ u in (0:ℝ)..t, C.speed u
theorem speed_pos (t : ℝ) : 0 < C.speed t := by
  obtain ⟨_,h,hh⟩ := C.lower; exact h.trans_le (hh t)

theorem arc_deriv (t : ℝ) : HasDerivAt C.arc (C.speed t) t :=
  (C.smooth.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem arc_smooth : ContDiff ℝ 2 C.arc := by
  rw [show (2:ℕ∞ω)=1+1 from rfl,contDiff_succ_iff_deriv]
  refine ⟨fun t => (C.arc_deriv t).differentiableAt,by simp,?_⟩
  simpa only [funext (fun t => (C.arc_deriv t).deriv)] using C.smooth.of_le (by decide : (1:ℕ∞ω) ≤ 2)

theorem mono : StrictMono C.arc := strictMono_of_deriv_pos
  (fun t => by rw [(C.arc_deriv t).deriv]; exact C.speed_pos t)

theorem onto : Function.Surjective C.arc := by
  obtain ⟨ε,hε,he⟩ := C.lower
  have bound {u v : ℝ} (h : u ≤ v) : (v-u)*ε ≤ C.arc v-C.arc u := by
    have hh := intervalIntegral.integral_mono_on (μ:=volume) h
      (f:=fun _ : ℝ => ε) (g:=C.speed) (continuous_const.intervalIntegrable _ _)
      (C.smooth.continuous.intervalIntegrable _ _) (fun t _ => he t)
    rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => C.arc_deriv t) (C.smooth.continuous.intervalIntegrable _ _)] at hh
    exact hh
  have zero : C.arc 0=0 := by simp [arc]
  intro y
  let R := |y|/ε
  have hp : 0 ≤ R := div_nonneg (abs_nonneg _) hε.le
  have eq : R*ε=|y| := div_mul_cancel₀ _ hε.ne'
  have up := bound (u:=0) hp
  have lo := bound (v:=0) (neg_nonpos.mpr hp)
  rw [zero,sub_zero,sub_zero,eq] at up
  rw [zero,zero_sub,zero_sub,neg_neg,eq] at lo
  have mem : y ∈ Icc (C.arc (-R)) (C.arc R) := ⟨by linarith [neg_abs_le y],(le_abs_self y).trans up⟩
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc (neg_le_self hp) C.arc_smooth.continuous.continuousOn mem
  exact ⟨t,ht⟩

def chart : ℝ ≃ₜ ℝ := (C.mono.orderIsoOfSurjective C.arc C.onto).toHomeomorph

theorem chart_apply (t : ℝ) : C.chart t = C.arc t := rfl

theorem inv_deriv (s : ℝ) : HasDerivAt C.chart.symm ((C.speed (C.chart.symm s))⁻¹) s := by
  apply HasDerivAt.of_local_left_inverse C.chart.symm.continuous.continuousAt
    (C.arc_deriv _) (C.speed_pos _).ne'
  exact Filter.Eventually.of_forall C.chart.apply_symm_apply

theorem inv_smooth : ContDiff ℝ 2 C.chart.symm := by
  apply Homeomorph.contDiff_symm_deriv (f':=C.speed) C.chart
  · exact fun x => (C.speed_pos x).ne'
  · exact C.arc_deriv
  · exact C.arc_smooth

end Clock
end KerrNewmanAdSMOTS.ArcLength
