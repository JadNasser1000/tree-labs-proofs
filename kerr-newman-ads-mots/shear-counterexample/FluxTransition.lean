import SeedTransition
noncomputable section
namespace Treelabs.FluxTransition
open Treelabs.SeedCharts Treelabs.SeedTime Treelabs.InitialConstraints Treelabs.Directions
open Treelabs.CollarFields Treelabs.BackgroundOverlap Treelabs.InversionGerm Filter
open scoped Topology Matrix
set_option maxHeartbeats 1200000
private def weight (z : Nagumo.Point) := 4/(b z^2)
private theorem weight_transform (z : Nagumo.Point) (hu : t z≠0) (hb : b z≠0) :
    (-det (jac z))*weight (invert z)=weight z := by
  rw [jacobian_determinant z hu]
  have h : b (invert z)=b z/t z := by
    unfold b; rw [inverse_radius z hu]; field_simp; ring
  unfold weight; rw [h]; field_simp
private theorem regular (y : I → ℝ) (hu : t (embed y)≠0) :
    ∀ᶠ p : Event in 𝓝 0, t (shiftX y p.2)≠0 ∧ b (shiftX y p.2)≠0 := by
  let z := fun p : Event => shiftX y p.2
  have zz : ContinuousAt z 0 := continuousAt_const.add ((angularMap.comp (ContinuousLinearMap.snd ℂ ℂ X)).continuous.continuousAt)
  have T : ContinuousAt t (z 0) := by unfold t; fun_prop
  have t0 : t (z 0)≠0 := nonzero y hu
  have b0 : b (z 0)≠0 := by simpa [z,shiftX,shift] using (center_data y)
  exact ((T.comp zz).eventually_ne t0).and (((continuousAt_const.add T).comp zz).eventually_ne b0)
private theorem flux (n : Bool) (y : I → ℝ) (hu : t (embed y)≠0) :
    let m := (transition y hu).pull
    let H := J y hu
    let src := data n y
    let dst := data (!n) (opposite y)
    (-H.det)*m (dst (.electric 0))=src (.electric 0) ∧
    H.det*m (dst (.magnetic 1 2))=src (.magnetic 1 2) := by
  let z := fun p : Event => shiftX y p.2
  let m := transition y hu
  let dst := initial (!n) (opposite y)
  let src := initial n y
  have dt : Tendsto (fun p : Event => (transitionF y p).2) (𝓝 0) (𝓝 0) :=
    (continuous_snd.continuousAt (x := (0:Event))).tendsto.comp m.tends
  have st := (continuous_snd.continuousAt (x := (0:Event))).tendsto (SeedGauss.prescribed_fluxes n y).1
  have sb := (continuous_snd.continuousAt (x := (0:Event))).tendsto (SeedGauss.prescribed_fluxes n y).2
  have de := dt (SeedGauss.prescribed_fluxes (!n) (opposite y)).1
  have db := dt (SeedGauss.prescribed_fluxes (!n) (opposite y)).2
  have sg : areaSign (!n)= -areaSign n := by cases n <;> norm_num [areaSign]
  constructor <;> rw [Matrix.det_fin_two] <;> apply Subtype.ext <;> apply Germ.coe_eq.mpr
  · filter_upwards [regular y hu,st,de] with p hr hs hd
    change (-det (jac (z p)))*dst (.electric 0) (transitionF y p).2=src (.electric 0) p.2
    change dst (.electric 0) (transitionF y p).2=weight (shiftX (opposite y) (step y p.2))*electric (!n) (shiftX (opposite y) (step y p.2)) at hd
    change src (.electric 0) p.2=weight (z p)*electric n (z p) at hs
    rw [hd,hs,opp_shift,show shiftX y p.2=z p from rfl,(signed_fields_overlap n _ hr.1 hr.2).1,← mul_assoc,weight_transform _ hr.1 hr.2]
  · filter_upwards [regular y hu,sb,db] with p hr hs hd
    change det (jac (z p))*dst (.magnetic 1 2) (transitionF y p).2=src (.magnetic 1 2) p.2
    change dst (.magnetic 1 2) (transitionF y p).2=areaSign (!n)*weight (shiftX (opposite y) (step y p.2))*magnetic (!n) (shiftX (opposite y) (step y p.2)) at hd
    change src (.magnetic 1 2) p.2=areaSign n*weight (z p)*magnetic n (z p) at hs
    rw [hd,hs,opp_shift,show shiftX y p.2=z p from rfl,(signed_fields_overlap n _ hr.1 hr.2).2,sg]
    linear_combination areaSign n*magnetic n (z p)*weight_transform (z p) hr.1 hr.2
/-- Densitized radial electric flux transforms with the absolute Jacobian on
the real slice. The tangential magnetic two-form uses the signed Jacobian. -/
theorem initial_maxwell_flux_overlap (n : Bool) (y : I → ℝ) (hu : t (embed y)≠0) :
    let m := (transition y hu).pull
    let H := J y hu
    let u := data n y
    let v := data (!n) (opposite y)
    (-H.det)*m (v (.electric 0))=u (.electric 0) ∧
      H.det*m (v (.magnetic 1 2))=u (.magnetic 1 2) := flux n y hu
end Treelabs.FluxTransition
