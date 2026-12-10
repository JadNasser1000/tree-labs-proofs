module
public import KerrNewmanAdSMOTS.AreaPatch

/-! Every meridian and area coordinate used in an interior spacetime patch
has the smoothness of the original metric, including the deformation lapse. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.LatitudePatch
open Set Real Filter Function SphereHorizon SphereAtlas StereographicMetric TubeBound AxialSphere
open PoleTensors (Plane ray ex ey)
open scoped Topology ContDiff
variable (D : Data)
local notation "I" => Ioo (-1:ℝ) 1

theorem raw_smooth : ContDiffOn ℝ ∞ D.raw.E I ∧ ContDiffOn ℝ ∞ D.raw.H I ∧ ContDiffOn ℝ ∞ D.raw.C I := by
  obtain ⟨e,h,c⟩ := Classical.choose_spec (metric_geometry D.metric)
  have r : ContDiffOn ℝ ∞ rAt I := fun _ hz => (radius_smooth hz).contDiffWithinAt
  have rayS : ContDiff ℝ ∞ ray := contDiff_id.prodMk contDiff_const
  have tensor := D.metric.north.smooth.comp_contDiffOn (rayS.comp_contDiffOn r)
  have val (u v : Plane) := (tensor.clm_apply (contDiffOn_const (c:=u))).clm_apply (contDiffOn_const (c:=v))
  have s : ContDiffOn ℝ ∞ (fun z => 1+(rAt z)^2) I := contDiffOn_const.add (r.pow 2)
  refine ⟨(((s.pow 2).mul (val ex ex)).div_const 4).congr e,
    (((s.pow 2).mul (val ey ey)).div_const 4).congr h,?_⟩
  exact (((s.pow 4).neg.mul (val ex ey)).div (contDiffOn_const.mul (r.pow 2))
    (fun z hz => mul_ne_zero (by norm_num) (pow_ne_zero 2 (radius hz).1.ne'))).congr c

theorem smooth_gauge : ContDiffOn ℝ ∞ (gauge D) I := by
  apply (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).mpr
  have reg := raw_smooth D
  refine ⟨fun z _ => (gauge_derivative D z).differentiableAt.differentiableWithinAt,
    (reg.2.2.div reg.2.1 (fun z hz => (D.raw.posH z (Ioo_subset_Icc_self hz)).ne')).congr ?_⟩
  intro z hz
  rw [(gauge_derivative D z).deriv]
  exact (eq_div_iff (D.raw.posH z (Ioo_subset_Icc_self hz)).ne').mpr (D.normalization.2 z (Ioo_subset_Icc_self hz)).2.1

theorem smooth_jac : ContDiffOn ℝ ∞ D.polar.jac I := by
  have reg := raw_smooth D
  have s : ContDiffOn ℝ ∞ D.density I := ((reg.1.mul reg.2.1).sub
    (((contDiffOn_const.sub (contDiffOn_id.pow 2)).pow 2).mul (reg.2.2.pow 2))).sqrt
    (fun z hz => (D.raw.posDet z (Ioo_subset_Icc_self hz)).ne')
  apply (s.div_const D.polar.radiusSq).congr
  intro z hz; rw [D.density_eq (Ioo_subset_Icc_self hz)]; rfl

theorem smooth_inverse_height : ContDiffOn ℝ ∞ D.polar.heightOfArea I := by
  apply contDiffOn_infty.mpr; intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr D.polar.heightOfArea_smooth.continuous.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    have j := ((smooth_jac D).of_le (m:=n) (by simp)).comp ih D.polar.inverse_maps.2
    exact ⟨fun z _ => (D.polar.inverse_deriv z).differentiableAt.differentiableWithinAt,by simp,
      (j.inv (fun z _ => (D.polar.jac_pos _).ne')).congr (fun z _ => (D.polar.inverse_deriv z).deriv)⟩

theorem smooth_orbit : ContDiffOn ℝ ∞ (Surface.reduced D).f I := by
  have raw := raw_smooth D
  have outer : ContDiffOn ℝ ∞ (fun z => (1-z^2)*D.raw.H z/D.polar.radiusSq) I :=
    ((contDiffOn_const.sub (contDiffOn_id.pow 2)).mul raw.2.1).div_const _
  apply (outer.comp (smooth_inverse_height D) D.polar.inverse_maps.2).congr
  intro x hx
  have h := D.normalization.2 _ (D.polar.inverse_maps.1 (Ioo_subset_Icc_self hx))
  change D.polar.curved.angular x=_
  rw [D.polar.angular_native (Ioo_subset_Icc_self hx)]
  change (1-_^2)*D.polar.h _^2/_=_
  rw [h.1]; rfl

theorem scalar_smooth_interior (v : Scalar) : ContDiffOn ℝ ∞ v.rep I := by
  have r : ContDiffOn ℝ ∞ rAt I := fun _ hz => (radius_smooth hz).contDiffWithinAt
  apply ((v.smooth 1 (by norm_num)).comp_contDiffOn r).congr
  intro z hz
  let p := SphereFields.meridian 1 (by norm_num) (rAt z)
  have eq : (height p).val=z := by
    change 1*((1-(rAt z)^2)/(1+(rAt z)^2))=z
    rw [(radius hz).2.1]; field_simp [show 1+z≠0 by linarith [hz.1]]; ring
  exact (congrArg v.rep eq).symm.trans (v.at_point p)

theorem smooth_speed (v : Scalar) : ContDiffOn ℝ ∞ (Surface.speed D v) I :=
  (scalar_smooth_interior v).comp (smooth_inverse_height D) D.polar.inverse_maps.2

theorem smooth_patch (origin : ℝ) {u : Plane} (hx : u.1∈I) : ContDiffAt ℝ ∞ (orthogonal D origin) u := by
  have z := ((smooth_inverse_height D).contDiffAt (isOpen_Ioo.mem_nhds hx)).comp u contDiffAt_fst
  have hz := D.polar.inverse_maps.2 hx
  have g := ((smooth_gauge D).contDiffAt (isOpen_Ioo.mem_nhds hz)).comp u z
  exact (tangent (q:=(D.polar.heightOfArea u.1,u.2-(gauge D (D.polar.heightOfArea u.1)-gauge D origin))) hz).1.comp u
    (z.prodMk (contDiffAt_snd.sub (g.sub contDiffAt_const)))

end KerrNewmanAdSMOTS.LatitudePatch
