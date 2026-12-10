module
public import KerrNewmanAdSMOTS.LatitudePatch

/-! The orthogonal area and longitude patch on a regular orbit, with the
metric and normal connection pulled back along its actual coordinate map. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.LatitudePatch
open Real Set Function Filter SphereHorizon SphereAtlas MeasureTheory TubeBound
open PoleTensors (Plane ex ey)
open scoped Topology ContDiff
variable (D : Data)

def gauge (z : ℝ) := PolarGauge.angleShift D.twist z

theorem gauge_derivative (z : ℝ) : HasDerivAt (gauge D) (D.twist z) z :=
  intervalIntegral.integral_hasDerivAt_right (D.normalization.1.continuous.intervalIntegrable _ _)
    (D.normalization.1.continuous.stronglyMeasurableAtFilter _ _) D.normalization.1.continuous.continuousAt

def orthogonal (origin : ℝ) (u : Plane) : Plane :=
  let z := D.polar.heightOfArea u.1
  position (z,u.2-(gauge D z-gauge D origin))

theorem orthogonal_frame (origin : ℝ) {u : Plane} (hx : u.1∈Ioo (-1:ℝ) 1) :
    let x := u.1; let z := D.polar.heightOfArea x; let θ := u.2-(gauge D z-gauge D origin)
    let F := orthogonal D origin; let T := fderiv ℝ F u; let j := D.polar.jac z
    T ex=j⁻¹ • mer z θ+(-(D.twist z*j⁻¹)) • az z θ ∧ T ey=az z θ := by
  let z := D.polar.heightOfArea u.1
  let θ := u.2-(gauge D z-gauge D origin)
  let a := (D.polar.jac z)⁻¹
  let g (v : Plane) := (D.polar.heightOfArea v.1,v.2-(gauge D (D.polar.heightOfArea v.1)-gauge D origin))
  have z' := (D.polar.inverse_deriv u.1).hasFDerivAt.comp u (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have s' := (gauge_derivative D z).hasFDerivAt.comp u z'
  have der : HasFDerivAt g _ u := z'.prodMk ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.sub
    (s'.sub (hasFDerivAt_const (gauge D origin) u)))
  have jt := tangent (q:=(z,θ)) (D.polar.inverse_maps.2 hx)
  have P := (jt.1.differentiableAt (by simp)).hasFDerivAt.comp u der
  have eu : fderiv ℝ g u ex=a • ex+(-(D.twist z*a)) • ey := by
    rw [der.fderiv]; apply Prod.ext <;> simp [a,z,ex,ey,smul_eq_mul,mul_comm]
  have ev : fderiv ℝ g u ey=ey := by
    rw [der.fderiv]; apply Prod.ext <;> simp [ey,smul_eq_mul]
  change fderiv ℝ (position ∘ g) u ex=_ ∧ fderiv ℝ (position ∘ g) u ey=_
  rw [P.fderiv,← der.fderiv]
  simp only [ContinuousLinearMap.comp_apply,eu,ev,map_add,map_smul]
  exact ⟨by rw [jt.2.1,jt.2.2],jt.2.2⟩

theorem area_coefficients (origin : ℝ) {u : Plane} (hx : u.1∈Ioo (-1:ℝ) 1) :
    let x := u.1; let F := orthogonal D origin; let g := D.metric.north.q (F u)
    let W := D.form.north (F u); let U := fderiv ℝ F u ex; let V := fderiv ℝ F u ey
    let d := Surface.reduced D
    g U U=D.polar.radiusSq/d.f x ∧ g U V=0 ∧ g V V=D.polar.radiusSq*d.f x ∧
      W U=d.ωx x ∧ W V=d.f x*d.w x := by
  let x := u.1
  let z := D.polar.heightOfArea x
  let θ := u.2-(gauge D z-gauge D origin)
  let M := D.metric.north.q (orthogonal D origin u)
  let W := D.form.north (orthogonal D origin u)
  let a := mer z θ
  let b := az z θ
  let j := D.polar.jac z
  let t := D.twist z
  have hz : z∈Ioo (-1:ℝ) 1 := D.polar.inverse_maps.2 hx
  have wpos : 0<1-z^2 := by nlinarith [mul_pos (sub_pos.mpr hz.2) (show 0<1+z by linarith [hz.1])]
  obtain ⟨m11,m12,m22,f1,f2⟩ := coefficients D hz θ
  change M a a=D.raw.E z/(1-z^2) at m11
  change M a b=(1-z^2)*D.raw.C z at m12
  change M b b=(1-z^2)*D.raw.H z at m22
  change W a=D.A z at f1
  change W b=(1-z^2)*D.B z at f2
  have m21 : M b a=M a b := D.metric.north.symmetric _ _ _
  obtain ⟨hh,tc,vc⟩ := D.normalization.2 z (Ioo_subset_Icc_self hz)
  change t*D.raw.H z=D.raw.C z at tc
  have angular : (Surface.reduced D).f x=(1-z^2)*D.polar.h z^2/D.polar.radiusSq :=
    D.polar.angular_native (Ioo_subset_Icc_self hx)
  have jv : j=D.polar.h z*D.polar.v z/D.polar.radiusSq := rfl
  have ov : (Surface.reduced D).ωx x=(D.A z-t*(1-z^2)*D.B z)/j := rfl
  have av : (Surface.reduced D).w x=D.polar.radiusSq*D.B z/D.polar.h z^2 := rfl
  obtain ⟨U,V⟩ := orthogonal_frame D origin hx
  change fderiv ℝ (orthogonal D origin) u ex=j⁻¹ • a+(-(t*j⁻¹)) • b at U
  change fderiv ℝ (orthogonal D origin) u ey=b at V
  change M _ _=_ ∧ M _ _=_ ∧ M _ _=_ ∧ W _=_ ∧ W _=_
  rw [U,V]; simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,m21,m11,m12,m22,f1,f2]
  rw [angular,ov,av,← tc,← hh,jv]
  rw [← tc,← hh] at vc
  have hn := (D.polar.h_pos z).ne'
  have vn := (D.polar.v_pos z).ne'
  have rn := D.polar.radiusSq_pos.ne'
  have Eeq : D.raw.E z=D.polar.v z^2+(1-z^2)^2*t^2*D.polar.h z^2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hn)
    linear_combination -vc
  rw [Eeq]
  refine ⟨?_,by ring,?_,?_,?_⟩
  · field_simp [wpos.ne',hn,vn,rn]
    ring
  · field_simp [rn]
  · field_simp [hn,vn,rn]; ring
  · field_simp [hn,rn]

end KerrNewmanAdSMOTS.LatitudePatch
