import ChartUniqueness
import RealIdentity
noncomputable section
namespace Treelabs.InversionGerm
open Treelabs.SeedCharts Treelabs.SeedTime Treelabs.Nagumo Treelabs.AnalyticGerms Treelabs.GermConstraints
open Treelabs.GermPullback Treelabs.Directions Treelabs.CollarFields Treelabs.Curvature Filter
open scoped Topology Matrix BigOperators
set_option maxHeartbeats 1000000
def opposite (y : I → ℝ) : I → ℝ := fun i => y i/(y 0^2+y 1^2)
theorem opp_embed (y : I → ℝ) : embed (opposite y)=invert (embed y) := by
  funext i; simp [opposite,embed,invert,t]
def angle (y : I → ℝ) (z : Point) := invert (embed y+z)-invert (embed y)
theorem angle_zero (y : I → ℝ) : angle y 0=0 := by simp [angle]
private theorem analytic_t (z : Point) : AnalyticAt ℂ t z :=
  (((ContinuousLinearMap.proj 0 : Point →L[ℂ] ℂ).analyticAt z).pow 2).add
    (((ContinuousLinearMap.proj 1 : Point →L[ℂ] ℂ).analyticAt z).pow 2)
theorem analytic_inversion (z : Point) (hu : t z≠0) : AnalyticAt ℂ invert z := by
  apply analyticAt_pi_iff.mpr; intro i
  exact ((ContinuousLinearMap.proj i : Point →L[ℂ] ℂ).analyticAt z).div (analytic_t z) hu
theorem analytic_angle (y : I → ℝ) (hu : t (embed y)≠0) : AnalyticAt ℂ (angle y) 0 := by
  have h : AnalyticAt ℂ invert (embed y+(0:Point)) := by rw [add_zero]; exact analytic_inversion _ hu
  exact (h.comp (f := fun z : Point => embed y+z) (analyticAt_const.add analyticAt_id)).sub analyticAt_const
def transitionF (y : I → ℝ) (p : Event) : Event :=
  (p.1,pack ((p.2 0),angle y (angularMap p.2)))
theorem transition_zero (y : I → ℝ) : transitionF y 0=0 := by
  apply Prod.ext; · rfl
  · change pack (0,angle y (angularMap 0))=0
    rw [map_zero,angle_zero]; exact map_zero _
theorem transition_analytic (y : I → ℝ) (hu : t (embed y)≠0) : AnalyticAt ℂ (transitionF y) 0 := by
  let x := ContinuousLinearMap.snd ℂ ℂ X
  let az := angularMap.comp x
  have h : AnalyticAt ℂ (angle y) (az 0) := by rw [map_zero]; exact analytic_angle y hu
  exact ((ContinuousLinearMap.fst ℂ ℂ X).analyticAt _).prod
    ((pack.analyticAt _).comp ((((ContinuousLinearMap.proj 0 : X →L[ℂ] ℂ).comp x).analyticAt _).prod (h.comp (az.analyticAt _))))
def transition (y : I → ℝ) (hu : t (embed y)≠0) : Map :=
  ⟨transitionF y,transition_zero y,transition_analytic y hu⟩
theorem opposite_regular (y : I → ℝ) (hu : t (embed y)≠0) : t (embed (opposite y))≠0 := by
  rw [opp_embed,inverse_radius _ hu]; exact one_div_ne_zero hu
theorem transition_inverse (y : I → ℝ) (hu : t (embed y)≠0) (a : A) :
    (transition y hu).pull ((transition (opposite y) (opposite_regular y hu)).pull a)=a := by
  obtain ⟨f,hf,rfl⟩ := represented a
  apply Subtype.ext; apply Germ.coe_eq.mpr
  let base := fun p : Event => embed y+angularMap p.2
  have ha : ContinuousAt base 0 := continuousAt_const.add
    ((angularMap.comp (ContinuousLinearMap.snd ℂ ℂ X)).continuous.continuousAt)
  have hb : t (base 0)≠0 := by simpa [base] using hu
  filter_upwards [((analytic_t (base 0)).continuousAt.comp ha).eventually_ne hb] with p hp
  have ang : angle (opposite y) (angle y (angularMap p.2))=angularMap p.2 := by
    simp only [angle,opp_embed,add_sub_cancel]
    rw [inversion_involutive _ (show t (embed y+angularMap p.2)≠0 from hp),inversion_involutive _ hu,add_sub_cancel_left]
  change f (transitionF (opposite y) (transitionF y p))=f p
  apply congrArg f; apply Prod.ext; · rfl
  · funext j; refine Fin.cases ?_ (fun i => ?_) j
    · rfl
    · exact congrFun ang i
end Treelabs.InversionGerm
