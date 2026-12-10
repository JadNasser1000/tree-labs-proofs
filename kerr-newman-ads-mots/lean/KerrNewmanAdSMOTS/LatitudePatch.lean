module
public import KerrNewmanAdSMOTS.NativeBound

/-! The regular two-dimensional latitude chart and its actual tangent vectors.
All five metric and normal-connection coefficients are read from the tensors
on the two-disk sphere used by the inequality. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.LatitudePatch
open Set Filter Function Real SphereAtlas StereographicMetric SphereHorizon
open PoleTensors (Plane ex ey ray)
open scoped Topology ContDiff
def dr (z : ℝ) := -(1+(rAt z)^2)^2/(4*rAt z)
def az (z θ : ℝ) := PoleTensors.rotate (cos θ) (sin θ) ((rAt z) • ey)
def mer (z θ : ℝ) := PoleTensors.rotate (cos θ) (sin θ) (dr z • ex)
def position (q : Plane) : Plane := (rAt q.1*cos q.2,rAt q.1*sin q.2)

theorem radius {z : ℝ} (hz : z∈Ioo (-1:ℝ) 1) : 0<rAt z ∧
    (rAt z)^2=(1-z)/(1+z) ∧ (1-z^2)*(1+(rAt z)^2)^2=4*(rAt z)^2 := by
  have n : 0<1+z := by linarith [hz.1]
  have h : 0<(1-z)/(1+z) := div_pos (sub_pos.mpr hz.2) n
  have r : rAt z=sqrt ((1-z)/(1+z)) := by simp [rAt,radSq]
  rw [r]; refine ⟨sqrt_pos.mpr h,sq_sqrt h.le,?_⟩
  rw [sq_sqrt h.le]; field_simp [n.ne']; ring

theorem radius_smooth {z : ℝ} (hz : z∈Ioo (-1:ℝ) 1) : ContDiffAt ℝ ∞ rAt z := by
  have n : 0<1+z := by linarith [hz.1]
  have eq : rAt=fun s : ℝ => sqrt ((1-s)/(1+s)) := by funext s; simp [rAt,radSq]
  rw [eq]; exact ((contDiffAt_const.sub contDiffAt_id).div (contDiffAt_const.add contDiffAt_id) n.ne').sqrt
    (div_pos (sub_pos.mpr hz.2) n).ne'

theorem radius_deriv {z : ℝ} (hz : z∈Ioo (-1:ℝ) 1) : HasDerivAt rAt (dr z) z := by
  have d := ((radius_smooth hz).differentiableAt (by simp)).hasDerivAt
  have n : 0<1+z := by linarith [hz.1]
  have der := (((hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_id z)).div
    ((hasDerivAt_const z (1:ℝ)).add (hasDerivAt_id z)) n.ne')
  have near : ∀ᶠ x in 𝓝 z, x∈Ioo (-1:ℝ) 1 := isOpen_Ioo.mem_nhds hz
  have eq : (fun x => (rAt x)^2) =ᶠ[𝓝 z] fun x => (1-x)/(1+x) :=
    near.mono (fun x hx => (radius hx).2.1)
  have val := (d.pow 2).unique (der.congr_of_eventuallyEq eq)
  have rp := (radius hz).1.ne'
  apply d.congr_deriv
  unfold dr; rw [(radius hz).2.1]
  simp at val
  field_simp [n.ne'] at val
  field_simp [n.ne',rp]
  linear_combination 2*val

theorem tangent {q : Plane} (z : q.1∈Ioo (-1:ℝ) 1) :
    ContDiffAt ℝ ∞ position q ∧ fderiv ℝ position q ex=mer q.1 q.2 ∧ fderiv ℝ position q ey=az q.1 q.2 := by
  have r := (radius_smooth z).comp q contDiffAt_fst
  have c : ContDiffAt ℝ ∞ (cos ∘ Prod.snd) q := Real.contDiff_cos.contDiffAt.comp q contDiffAt_snd
  have s : ContDiffAt ℝ ∞ (sin ∘ Prod.snd) q := Real.contDiff_sin.contDiffAt.comp q contDiffAt_snd
  have u := (radius_deriv z).hasFDerivAt.comp q (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have v := (Real.hasDerivAt_cos q.2).hasFDerivAt.comp q (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have w := (Real.hasDerivAt_sin q.2).hasFDerivAt.comp q (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have df : HasFDerivAt position _ q := (u.mul v).prodMk (u.mul w)
  refine ⟨(r.mul c).prodMk (r.mul s),?_,?_⟩ <;> rw [df.fderiv]
  all_goals apply Prod.ext <;> simp [mer,az,PoleTensors.rotate,ex,ey,smul_eq_mul,mul_comm]

theorem coefficients (D : Data) {z : ℝ} (hz : z∈Ioo (-1:ℝ) 1) (θ : ℝ) :
    let p := position (z,θ); let G := D.metric.north.q p; let W :=  D.form.north p
    let u := mer z θ; let v := az z θ
    G u u = D.raw.E z/(1-z^2) ∧ G u v=(1-z^2)*D.raw.C z ∧ G v v=(1-z^2)*D.raw.H z ∧
      W u=D.A z ∧ W v=(1-z^2)*D.B z := by
  have unit := Real.cos_sq_add_sin_sq θ
  have eq : position (z,θ)=PoleTensors.rotate (cos θ) (sin θ) (ray (rAt z)) := by
    apply Prod.ext <;> simp [position,PoleTensors.rotate,ray,mul_comm]
  have met := D.metric.north.invariant _ _ unit (ray (rAt z))
  have form := D.form.ninv _ _ unit (ray (rAt z))
  obtain ⟨rawE,rawH,rawC⟩ := Classical.choose_spec (metric_geometry D.metric)
  have e : D.raw.E z=SphereAtlas.E D.metric z := rawE hz
  have h : D.raw.H z=SphereAtlas.H D.metric z := rawH hz
  have c : D.raw.C z=SphereAtlas.C D.metric z := rawC hz
  have rel := (radius hz).2.2
  have rn := (radius hz).1.ne'
  have zm : 0<1-z^2 := by nlinarith [mul_pos (sub_pos.mpr hz.2) (show 0<1+z by linarith [hz.1])]
  dsimp only
  rw [eq]; simp only [mer,az,met,form,map_smul,smul_apply,smul_eq_mul,e,h,c,
    D.form_coefficients.2.2.1 hz,D.form_coefficients.2.2.2 hz]
  unfold E H C radial azimuth dr
  let r := rAt z
  change (-(1+r^2)^2/(4*r)) * ((-(1+r^2)^2/(4*r))*_) = _ ∧ _
  have fact : 1-z^2=4*(rAt z)^2/(1+(rAt z)^2)^2 := (eq_div_iff (by positivity)).mpr rel
  dsimp only [r]; rw [fact]
  have pos : (1+(rAt z)^2)≠0 := by positivity
  refine ⟨?_,?_,?_,?_,?_⟩ <;> field_simp [rn,pos]; ring

end KerrNewmanAdSMOTS.LatitudePatch
