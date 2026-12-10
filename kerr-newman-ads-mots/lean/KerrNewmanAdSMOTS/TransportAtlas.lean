module
public import KerrNewmanAdSMOTS.TransportFields

/-! Transfer of the native metric and normal one-form to the two disks used
by the horizon inequality. The native symmetry equations are local in time. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.SphereOrbits.NativeTensors
open Set Filter Function Topology AxialSphere RotationAtlas Complex Real ActionMetric AreaAction
open PoleTensors (Plane Form Tensor)
open scoped Topology ContDiff

namespace Pair
variable (D : Pair) (A : SmoothAction)

def Invariant := ∀ d (hd : d^2=1) p, ∀ᶠ t in 𝓝 (0:ℝ),
  D.inChart d p=pull (D.inChart d (localAction A.act d hd (t,p)))
    (fderiv ℝ (fun u => localAction A.act d hd (t,u)) p)

private theorem action_smooth (t : ℝ) : SphereSmooth (fun x => (A.act t x).val) := fun a ha =>
  (A.ambientRegular a ha).comp (contDiff_id.prodMk contDiff_const)

private theorem small_time (inv : D.Invariant A) {P : Plane → Sphere} {p : Plane}
    (sp : ContDiffAt ℝ ∞ (fun u => (P u).val) p) :
    ∀ᶠ t in 𝓝 (0:ℝ), D.atPlot (A.act t ∘ P) p=D.atPlot P p := by
  have cont : ContinuousAt P p := tendsto_subtype_rng.mpr sp.continuousAt
  have chart (d : ℝ) (hd : d^2=1) (inside : P p∈domain d) :
      ∀ᶠ t in 𝓝 (0:ℝ), D.atPlot (A.act t ∘ P) p=D.atPlot P p := by
    let u := coords d ∘ P
    let b := u p
    have eb : embed d hd b=P p := right_inv d hd _ inside
    have us := smooth_coords sp d inside
    have cover := cont.eventually ((CircleIsometry.domain_open d).mem_nhds inside)
    have zero : A.act 0 (P p)∈domain d := A.identity _ ▸ inside
    have around := (A.continuousTime (P p)).eventually ((CircleIsometry.domain_open d).mem_nhds zero)
    filter_upwards [around,inv d hd b] with t hy it
    let F (u : Plane) := localAction A.act d hd (t,u)
    have cs : ContDiffAt ℝ ∞ F b := (A.local_smooth d hd (t,b) (eb.symm ▸ hy)).comp b
      (contDiffAt_const.prodMk contDiffAt_id)
    have eq : coords d ∘ (A.act t ∘ P) =ᶠ[𝓝 p] F ∘ u :=
      cover.mono fun z hz => congrArg (fun s => coords d (A.act t s)) (right_inv d hd _ hz).symm
    have der := (((cs.differentiableAt (by simp)).hasFDerivAt.comp p (us.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq eq).fderiv
    rw [D.atPlot_chart (P:=A.act t ∘ P) ((action_smooth A t).along sp) hd hy,D.atPlot_chart sp hd inside]
    change pull (D.inChart d ((coords d ∘ (A.act t ∘ P)) p)) _=pull (D.inChart d b) _
    rw [eq.self_of_nhds,der,it]; rfl
  rcases covers (P p) with n|s
  · exact chart 1 (by norm_num) n
  · exact chart (-1) (by norm_num) s

theorem invariant_atPlot (inv : D.Invariant A) {P : Plane → Sphere} {p : Plane}
    (sp : ContDiffAt ℝ ∞ (fun u => (P u).val) p) (t : ℝ) :
    D.atPlot (A.act t ∘ P) p=D.atPlot P p := by
  let f (s : ℝ) := D.atPlot (A.act s ∘ P) p
  have loc : IsLocallyConstant f := IsLocallyConstant.iff_eventually_eq f |>.mpr fun s => by
    have around := D.small_time A inv (P:=A.act s ∘ P) ((action_smooth A s).along sp)
    have tend : Tendsto (fun z : ℝ => z-s) (𝓝 s) (𝓝 0) := by simpa only [sub_self] using (show Continuous (fun z : ℝ => z-s) from continuous_id.sub continuous_const).tendsto s
    filter_upwards [tend.eventually around] with y h
    have eq : A.act (y-s) ∘ (A.act s ∘ P)=A.act y ∘ P := funext fun z => by
      change A.act (y-s) (A.act s (P z))=A.act y (P z); rw [← A.add,sub_add_cancel]
    rwa [eq] at h
  have eq : A.act 0 ∘ P=P := funext fun _ => A.identity _
  simpa only [f,eq] using loc.apply_eq_of_preconnectedSpace t 0

def parametrization {H : Sphere → ℝ} (R : RotationCoordinate A H) (a : ℝ) (ha : a^2=1) :=
  R.equiv.symm ∘ embed a ha

def rotation (c s : ℝ) : Plane →L[ℝ] Plane :=
  (c • fstL-s • sndL).prod (s • fstL+c • sndL)

theorem rotation_invariant (inv : D.Invariant A) {H : Sphere → ℝ} (R : RotationCoordinate A H)
    (inverse : SphereSmooth (fun y => (R.equiv.symm y).val)) (a : ℝ) (ha : a^2=1)
    {c s : ℝ} (unit : c^2+s^2=1) (p : Plane) :
    let P := parametrization A R a ha
    pull (D.atPlot P (PoleTensors.rotate c s p)) (rotation c s)=D.atPlot P p := by
  let P := parametrization A R a ha
  let u : Circle := ⟨Complex.mk c s,mem_sphere_zero_iff_norm.mpr (by
    have q := Complex.sq_norm (Complex.mk c s); rw [Complex.normSq_apply] at q
    change ‖Complex.mk c s‖^2=c*c+s*s at q
    nlinarith [norm_nonneg (Complex.mk c s)])⟩
  obtain ⟨t,et⟩ := all_rotations u
  have eq : P ∘ rotation c s=A.act t ∘ P := funext fun z => by
    change R.equiv.symm (embed a ha (PoleTensors.rotate u.val.re u.val.im z))=_
    rw [RotationAtlas.equivariant,← et,R.inverse_rotation]; rfl
  have via := D.along_comp (P:=P) (g:=rotation c s) (p:=p) (inverse a ha).contDiffAt (rotation c s).contDiff.contDiffAt
  rw [eq,(rotation c s).fderiv] at via
  exact via.symm.trans (D.invariant_atPlot A inv (inverse a ha).contDiffAt t)

theorem disk_overlap {H : Sphere → ℝ} (R : RotationCoordinate A H)
    (inverse : SphereSmooth (fun y => (R.equiv.symm y).val)) {p : Plane} (np : p≠0) :
    let n := parametrization A R 1 (by norm_num); let s := parametrization A R (-1) (by norm_num)
    D.atPlot s p=pull (D.atPlot n (SphereAtlas.inversion p)) (fderiv ℝ SphereAtlas.inversion p) := by
  let n := parametrization A R 1 (by norm_num)
  let s := parametrization A R (-1) (by norm_num)
  have coord (q : Plane) (nz : q≠0) : s q=n (SphereAtlas.inversion q) := by
    have d := RotationAtlas.overlap (-1) (by norm_num) nz
    rw [neg_neg] at d
    have inside : embed (-1) (by norm_num) q∈domain 1 := by
      change 0<1+1*(-1*((1-RotationAtlas.q q)/(1+RotationAtlas.q q)))
      have pos := q_pos nz
      field_simp [show 0<1+RotationAtlas.q q by linarith]; linarith
    exact congrArg R.equiv.symm (by rw [← d,right_inv _ _ _ inside])
  have near : ∀ᶠ q in 𝓝 p, q≠0 := isOpen_ne.mem_nhds np
  have eq := near.mono (fun q nq => coord q nq)
  have congruent {P Q : Plane → Sphere} (h : P =ᶠ[𝓝 p] Q) : D.atPlot P p=D.atPlot Q p := by
    have e := h.self_of_nhds
    have chart (d : ℝ) : D.chartValue d P p=D.chartValue d Q p := by
      unfold chartValue; rw [e,(h.fun_comp (coords d)).fderiv_eq]
    unfold atPlot; rw [e]; split <;> apply chart
  apply (congruent (P:=s) (Q:=n ∘ SphereAtlas.inversion) eq).trans
  exact D.along_comp (inverse 1 (by norm_num)).contDiffAt (RotationAtlas.smooth_transition.contDiffAt (isOpen_ne.mem_nhds np))

end Pair
end KerrNewmanAdSMOTS.SphereOrbits.NativeTensors
