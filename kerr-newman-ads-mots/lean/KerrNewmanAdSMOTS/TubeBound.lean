module
public import KerrNewmanAdSMOTS.TubeExpansion
/-! Local affine rescalings of the canonical area coordinates relate
the ambient focusing formula to the physical sphere bound. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.TubeBound
open Set Real Filter TubeMetric TubeCurvature TubeDifferential
open scoped Topology ContDiff

def coord (x a y : ℝ) := x+a*y
def profile (f : ℝ → ℝ) (x a : ℝ) (y : ℝ) := f (coord x a y)/f x

private theorem coord_d (x a y : ℝ) : HasDerivAt (coord x a) a y := by
  change HasDerivAt (fun t : ℝ => x+a*t) a y
  simpa only [Pi.add_def, id_eq, zero_add, mul_one] using ((hasDerivAt_const y x).add ((hasDerivAt_id y).const_mul a))

theorem profile_jets {f df ddf : ℝ → ℝ} {x : ℝ} (a : ℝ)
    (reg : ∀ᶠ z in 𝓝 x, HasDerivAt f (df z) z) (reg' : HasDerivAt df (ddf x) x) :
    deriv (profile f x a) 0=df x*a/f x ∧ deriv (deriv (profile f x a)) 0=ddf x*a^2/f x := by
  have zero : coord x a 0=x := by simp [coord]
  have near := ((coord_d x a 0).continuousAt.tendsto).eventually (zero.symm ▸ reg)
  have eq : deriv (profile f x a) =ᶠ[𝓝 0] (fun y => df (coord x a y)*a/f x) :=
    near.mono (fun y h => ((h.comp y (coord_d x a y)).div_const _).deriv)
  have d := (((reg'.comp_of_eq 0 (coord_d x a 0) zero.symm).mul_const a).div_const (f x)).deriv
  refine ⟨by simpa only [zero] using eq.self_of_nhds,?_⟩
  rw [eq.deriv_eq]
  exact d.trans (by ring)

/-- Matching the physical fields means equality of their values on the
leaf, as germs. All derivatives of these values follow by calculus. -/
structure Matches (D : ReducedData) (s : ℝ → ℝ) (x R : ℝ) (M : Metric) : Prop where
  angular : M.h =ᶠ[𝓝 0] profile D.f x (sqrt (D.f x)/R)
  lapse : M.b =ᶠ[𝓝 0] profile s x (sqrt (D.f x)/R)
  radialForm : (M.rotation 2 ∘ ray 2) =ᶠ[𝓝 0]
    (fun y => sqrt (D.f x)/R*D.ωx (coord x (sqrt (D.f x)/R) y))
  angularForm : (M.rotation 3 ∘ ray 3) =ᶠ[𝓝 0] (fun _ => sqrt (D.f x)/R*D.w x)
  einstein : normalEinstein M.d M.e=(-D.μ+(D.ψE' x)^2+(D.ψB' x)^2+D.S x)/R^2

theorem reduced_variation (D : ReducedData) {s : ℝ → ℝ} (hs : ContDiff ℝ 2 s) {x R : ℝ}
    (hx : x ∈ Ioo (-1:ℝ) 1) (hr : 0<R) (pos : 0<s x) (M : Metric)
    (matchFields : Matches D s x R M) (mots : M.theta 0=0) :
    R^2*s x*deriv M.theta 0=D.redOp s (deriv s) (deriv (deriv s)) x := by
  let a := sqrt (D.f x)/R
  have hc := Ioo_subset_Icc_self hx
  have hsf : ∀ᶠ z in 𝓝 x, HasDerivAt D.f (D.f' z) z :=
    mem_of_superset (isOpen_Ioo.mem_nhds hx) (fun z hz => D.hf_deriv z (Ioo_subset_Icc_self hz))
  have hf := profile_jets (ddf:=D.f'') a hsf (D.hf'_deriv _ hc)
  have dds : ContDiff ℝ 1 (deriv s) := hs.deriv'
  have sp := profile_jets (ddf:=deriv (deriv s)) a
    (Eventually.of_forall (fun z => (hs.differentiable (by decide) z).hasDerivAt))
    ((dds.differentiable (by decide) x).hasDerivAt)
  have h0 : coord x a 0=x := by simp [coord]
  have valX : M.rotation 2 0=a*D.ωx x := by simpa [ray,coord,a] using matchFields.radialForm.self_of_nhds
  have valA : M.rotation 3 0=a*D.w x := by simpa [ray,a] using matchFields.angularForm.self_of_nhds
  have dw : deriv (M.rotation 2 ∘ ray 2) 0=a*(D.ωx' x*a) := by
    exact matchFields.radialForm.deriv_eq.trans (((D.hωx_deriv x hc).comp_of_eq 0 (coord_d x a 0) h0.symm).const_mul a).deriv
  have da : deriv (M.rotation 3 ∘ ray 3) 0=0 := matchFields.angularForm.deriv_eq.trans (deriv_const ..)
  have v := (M.focusing mots).deriv
  rw [matchFields.angular.deriv_eq.trans hf.1, matchFields.angular.deriv.deriv_eq.trans hf.2,
    matchFields.lapse.deriv_eq.trans sp.1,matchFields.lapse.deriv.deriv_eq.trans sp.2,
    valX,valA,dw,da,matchFields.einstein] at v
  rw [v]
  unfold ReducedData.redOp ReducedData.potential a
  have hp := D.hf_pos x hx
  have sq := sq_sqrt hp.le
  field_simp [hr.ne',hp.ne',pos.ne']
  ring_nf
  simp only [sq]; ring

namespace Surface
open SphereHorizon
variable (D : Data)
def reduced := (D.fields.fields D.polar).reduced
def speed (s : Scalar) := s.rep ∘ D.polar.heightOfArea

theorem physical_bound (s : Scalar) (positive : ∀ p, 0<s.fn p)
    (tubes : ∀ x ∈ Ioo (-1:ℝ) 1, ∃ M : Metric,
      Matches (reduced D) (speed D s) x (sqrt D.polar.radiusSq) M ∧ M.theta 0=0 ∧ 0≤deriv M.theta 0)
    (hΛ : D.Λ*D.area<4*π) :
    let Q2 := (D.charge D.electric.rep)^2+(D.charge D.magnetic.rep)^2
    (8*π*D.spin)^2+(4*π*Q2)^2 ≤ D.area^2*(1-D.Λ*D.area/(4*π))*
      (1-D.Λ*D.area/(12*π))-(2/3:ℝ)*D.Λ*D.area^2*Q2 := by
  apply D.surface_bound s positive _ hΛ
  intro z hz
  let x := D.polar.areaOfHeight z
  have inv : D.polar.heightOfArea x=z := D.polar.inverse_forward z
  have hx : x ∈ Ioo (-1:ℝ) 1 := by
    constructor
    · exact D.polar.inverse_mono.lt_iff_lt.mp (by rw [D.polar.inverse_ends.1,inv]; exact hz.1)
    · exact D.polar.inverse_mono.lt_iff_lt.mp (by rw [D.polar.inverse_ends.2,inv]; exact hz.2)
  obtain ⟨M,c,h0,stable⟩ := tubes x hx
  have ps : 0<speed D s x := by
    change 0<s.rep (D.polar.heightOfArea x); rw [inv]
    change 0<s.rep (AxialSphere.height (AxialSphere.sectionPoint ⟨z,Ioo_subset_Icc_self hz⟩))
    rw [s.at_point]; exact positive _
  have eq := reduced_variation (reduced D) (s.reg.comp D.polar.heightOfArea_smooth) hx
    (sqrt_pos.mpr D.polar.radiusSq_pos) ps M c h0
  have h : 0≤(reduced D).redOp (speed D s) (deriv (speed D s)) (deriv (deriv (speed D s))) x :=
    eq ▸ mul_nonneg (mul_nonneg (sq_nonneg _) ps.le) stable
  rw [reduced,speed,D.fields.operator_eq D.polar s.reg hx,inv,← D.operator_transport s hz] at h
  exact nonneg_of_mul_nonneg_right h D.polar.radiusSq_pos

end Surface
end KerrNewmanAdSMOTS.TubeBound
