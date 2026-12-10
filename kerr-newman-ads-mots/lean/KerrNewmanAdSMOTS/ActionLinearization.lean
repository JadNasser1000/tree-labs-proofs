module
public import KerrNewmanAdSMOTS.ActionPoles
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Smooth local linearization of a periodic plane action at a fixed
point, by averaging over a full period. Time is measured in turns. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.ActionLinearization
open Set Real Filter MeasureTheory
open PoleTensors (Plane)
open scoped Topology ContDiff
structure PlaneAction where
  flow : Plane × ℝ → Plane
  smooth : ContDiff ℝ ∞ flow
  identity : ∀ x, flow (x,0)=x
  compose : ∀ x t s, flow (flow (x,s),t)=flow (x,t+s)
  periodic : ∀ x, Function.Periodic (fun t => flow (x,t)) 1
  fixed : ∀ t, flow (0,t)=0

namespace PlaneAction
variable (A : PlaneAction)
def spatial : Plane →L[ℝ] Plane × ℝ := (ContinuousLinearMap.id ℝ Plane).prod 0
def linear (t : ℝ) := (fderiv ℝ A.flow (0,t)).comp spatial

private theorem slice (x : Plane) (t : ℝ) : HasFDerivAt (fun y => A.flow (y,t))
    ((fderiv ℝ A.flow (x,t)).comp spatial) x :=
  (A.smooth.differentiable (by decide) _).hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))

theorem linear_add (t s : ℝ) : A.linear (t+s)=(A.linear t).comp (A.linear s) := by
  have outer : HasFDerivAt (fun y => A.flow (y,t)) (A.linear t) (A.flow (0,s)) := by
    rw [A.fixed]; exact A.slice 0 t
  have chain := outer.comp 0 (A.slice 0 s)
  have eq : (fun y => A.flow (y,t)) ∘ (fun y => A.flow (y,s))=fun y => A.flow (y,t+s) :=
    funext (fun y => A.compose y t s)
  rw [eq] at chain
  exact (A.slice 0 (t+s)).unique chain

theorem linear_zero : A.linear 0=.id ℝ Plane := by
  have s := A.slice 0 0
  rw [show (fun y => A.flow (y,0))=id from funext A.identity] at s
  exact s.unique (hasFDerivAt_id _)

private theorem linear_periodic : Function.Periodic A.linear 1 := by
  intro t
  have eq : (fun x => A.flow (x,t+1))=(fun x => A.flow (x,t)) := funext (fun x => A.periodic x t)
  have s := A.slice 0 (t+1)
  rw [eq] at s
  exact s.unique (A.slice 0 t)

private theorem linear_smooth : ContDiff ℝ ∞ A.linear := by
  have r := A.smooth.fderiv_right (m:=∞) (by simp)
  have g : ContDiff ℝ ∞ (fun t : ℝ => ((0:Plane),t)) := contDiff_const.prodMk contDiff_id
  exact (r.comp g).clm_comp contDiff_const

def integrand (z : Plane × ℝ) := A.linear (-z.2) (A.flow z)
def average (x : Plane) := ∫ t in (0:ℝ)..1, A.integrand (x,t)
private theorem integrand_smooth : ContDiff ℝ ∞ A.integrand :=
  ((A.linear_smooth.comp contDiff_snd.neg).clm_apply A.smooth)

theorem average_smooth : ContDiff ℝ ∞ A.average := by
  have h := ContDiff.parametric_integral (μ:=volume) (n:=⊤) (f:=fun x t => A.integrand (x,t))
    (isCompact_Icc (a:=(0:ℝ)) (b:=1)) (Ioc_subset_Icc_self) (by simp) A.integrand_smooth
  unfold average; simpa only [intervalIntegral.integral_of_le zero_le_one] using h

theorem average_derivative : HasFDerivAt A.average (ContinuousLinearMap.id ℝ Plane) 0 := by
  have d (t : ℝ) : fderiv ℝ (fun x => A.integrand (x,t)) 0=ContinuousLinearMap.id ℝ Plane := by
    have h := ((A.linear (-t)).hasFDerivAt.comp 0 (A.slice 0 t)).fderiv
    change fderiv ℝ ((A.linear (-t)) ∘ (fun x => A.flow (x,t))) 0=_
    rw [h]; change (A.linear (-t)).comp (A.linear t)=_
    rw [← A.linear_add,neg_add_cancel,A.linear_zero]
  have h := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ:=volume) (a:=0) (b:=1)
    (f:=fun x t => A.integrand (x,t)) (univ_mem : (univ : Set Plane)∈𝓝 0)
    ((A.integrand_smooth.of_le (by simp : (1:ℕ∞ω)≤∞)).contDiffOn)
  unfold average; simpa only [d,intervalIntegral.integral_const,sub_zero,one_smul] using h

theorem average_fixed : A.average 0=0 := by simp [average,integrand,A.fixed]

theorem average_equivariant (s : ℝ) (x : Plane) : A.average (A.flow (x,s))=A.linear s (A.average x) := by
  let g (t : ℝ) := A.integrand (x,t)
  have periodic : Function.Periodic g 1 := by
    intro t
    change A.linear (-(t+1)) (A.flow (x,t+1))=A.linear (-t) (A.flow (x,t))
    rw [show A.flow (x,t+1)=A.flow (x,t) from A.periodic x t,show -(t+1)= -t-1 by ring,A.linear_periodic.sub_eq]
  have eq (t : ℝ) : A.integrand (A.flow (x,s),t)=A.linear s (g (t+s)) := by
    unfold g integrand
    rw [A.compose,← ContinuousLinearMap.comp_apply,← A.linear_add,show s+ -(t+s)= -t by ring]
  have cont : Continuous g := A.integrand_smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have integral : (∫ t in (0:ℝ)..1, g (t+s))=∫ t in (0:ℝ)..1, g t := by
    rw [intervalIntegral.integral_comp_add_right]; simpa only [zero_add,add_comm 1 s] using periodic.intervalIntegral_add_eq s 0
  unfold average
  simp_rw [eq]
  have hc : Continuous (fun t : ℝ => g (t+s)) := cont.comp (continuous_id.add continuous_const)
  rw [(A.linear s).intervalIntegral_comp_comm (hc.intervalIntegrable (μ:=volume) 0 1),integral]

/-- A genuine smooth change of coordinates intertwines the action and
its tangent representation near the fixed point. -/
theorem local_chart : ∃ c : OpenPartialHomeomorph Plane Plane, (0:Plane)∈c.source ∧
    c 0=0 ∧ ContDiff ℝ ∞ c ∧ ContDiffAt ℝ ∞ c.symm 0 ∧
    ∀ t x, c (A.flow (x,t))=A.linear t (c x) := by
  have d : HasFDerivAt A.average (ContinuousLinearEquiv.refl ℝ Plane : Plane →L[ℝ] Plane) 0 := A.average_derivative
  have sm := A.average_smooth.contDiffAt (x:=0)
  have inv := sm.to_localInverse d (by simp)
  rw [A.average_fixed] at inv
  exact ⟨sm.toOpenPartialHomeomorph _ d (by simp),sm.mem_toOpenPartialHomeomorph_source d (by simp),
    A.average_fixed,A.average_smooth,inv,A.average_equivariant⟩

end PlaneAction
end KerrNewmanAdSMOTS.ActionLinearization
