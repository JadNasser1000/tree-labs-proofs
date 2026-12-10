module
public import KerrNewmanAdSMOTS.SmoothRotation
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Smooth conjugacy between the native effective circle action and the ordinary
rotations. Smoothness is expressed in both ordinary stereographic charts. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.SphereOrbits
open Filter Set Function Topology AxialSphere RotationAtlas Complex Real SpherePotential
open PoleTensors (Plane)
open scoped Topology ContDiff

def SphereSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Sphere → E) :=
  ∀ a ha, ContDiff ℝ ∞ (f ∘ embed a ha)

theorem embedding_smooth (a : ℝ) (ha : a^2=1) : ContDiff ℝ ∞ (fun q => (embed a ha q).val) := by
  have s : ContDiff ℝ ∞ RotationAtlas.q := (contDiff_fst.pow 2).add (contDiff_snd.pow 2)
  have n (p : Plane) : 1+RotationAtlas.q p≠0 := by linarith [q_nonneg p]
  apply ContDiff.prodMk
  · exact contDiff_const.mul ((contDiff_const.sub s).div (contDiff_const.add s) n)
  · exact Complex.equivRealProdCLM.symm.contDiff.comp
      (((contDiff_const.mul contDiff_fst).div (contDiff_const.add s) n).prodMk
       ((contDiff_const.mul contDiff_snd).div (contDiff_const.add s) n))

theorem chart_contains (a : ℝ) (ha : a^2=1) (p : Plane) : embed a ha p∈domain a := by
  change 0<1+a*(embed a ha p).val.1; rw [denom]; exact div_pos (by norm_num) (by linarith [q_nonneg p])

theorem locally_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Sphere → E} {a : ℝ} {ha : a^2=1} {p : Plane} (s : ContDiffAt ℝ ∞ (f ∘ embed a ha) p)
    (d : ℝ) (hd : d^2=1) (q : Plane) (same : embed d hd q=embed a ha p) :
    ContDiffAt ℝ ∞ (f ∘ embed d hd) q := by
  let g := coords a ∘ embed d hd
  have inside := same.symm ▸ chart_contains a ha p
  have c := (embedding_smooth d hd).contDiffAt (x:=q)
  have n : 1+a*(embed d hd q).val.1≠0 := inside.out.ne'
  have den : ContDiffAt ℝ ∞ (fun u => 1+a*(embed d hd u).val.1) q := contDiffAt_const.add (contDiffAt_const.mul c.fst)
  have gs : ContDiffAt ℝ ∞ g q := ((Complex.reCLM.contDiff.contDiffAt.comp q c.snd).div den n).prodMk
    ((Complex.imCLM.contDiff.contDiffAt.comp q c.snd).div den n)
  have gq : g q=p := by change coords a (embed d hd q)=_; rw [same,left_inv]
  apply ((gq.symm ▸ s).comp q gs).congr_of_eventuallyEq
  have near := ((CircleIsometry.open_chart d hd).continuous.tendsto q).eventually ((CircleIsometry.domain_open a).mem_nhds inside)
  exact near.mono (fun u hu => congrArg f (right_inv a ha _ hu).symm)

namespace RotationCoordinate
variable {A : SmoothAction} {H : Sphere → ℝ} (R : RotationCoordinate A H)

theorem forward_smooth (h : A.Potential H) (m : A.SmoothMetric) {v : Mode A} (uses : R.Uses v)
    (reg : ∀ x∈A.flow.moving, v.fn x≠0) (poles : ∀ x∉A.flow.moving, v.PoleAt x) :
    SphereSmooth (fun x => (R.equiv x).val) := by
  intro a ha
  apply contDiff_iff_contDiffAt.mpr
  intro p
  apply ContDiffAt.prodMk (R.height_smooth h m a ha).contDiffAt
  by_cases moving : embed a ha p∈A.flow.moving
  · exact R.regular_longitude h m v uses reg _ _ _ moving
  · obtain ⟨d,hd,q,rep,zero,inj⟩ := poles _ moving
    obtain ⟨b,bs,_,eq⟩ := R.polar_longitude h m v uses d hd q (rep.symm ▸ zero) inj
    exact locally_smooth (( (Complex.ofRealCLM.contDiff.contDiffAt.comp q bs).mul
      (v.smooth d hd).contDiffAt).congr_of_eventuallyEq eq) a ha p rep.symm

private theorem angle_smooth : ContDiffAt ℝ ∞ (fun u : ℂ => u.arg/(2*π)) 1 := by
  have log := (Complex.contDiffAt_log (n:=∞) Complex.one_mem_slitPlane).restrict_scalars ℝ
  simpa only [Function.comp_def,Complex.imCLM_apply,Complex.log_im] using (Complex.imCLM.contDiff.contDiffAt.comp 1 log).div_const (2*π)

private theorem turn_arg {u : ℂ} (unit : ‖u‖=1) : phase (u.arg/(2*π))=u := by
  have val := Complex.norm_mul_exp_arg_mul_I u
  rw [unit,Complex.ofReal_one,one_mul] at val
  change Complex.exp _=u
  convert val using 2
  push_cast; field_simp [Real.pi_ne_zero]

theorem regular_inverse (h : A.Potential H) (m : A.SmoothMetric) (forward : SphereSmooth (fun x => (R.equiv x).val))
    (a : ℝ) (ha : a^2=1) (q : Plane) (move : R.equiv.symm (embed a ha q)∈A.flow.moving) :
    ContDiffAt ℝ ∞ (fun u => (R.equiv.symm (embed a ha u)).val) q := by
  let e := embed a ha
  let x := R.equiv.symm (e q)
  have atx : R.equiv x=e q := R.equiv.apply_symm_apply _
  let height0 (u : Plane) := R.lower+((e u).val.1+1)*(R.upper-R.lower)/2
  have Hx : height0 q=H x := by
    have eq := R.height_eq x; rw [atx] at eq
    have pos := (sub_pos.mpr R.increasing).ne'
    field_simp [pos] at eq
    dsimp [height0]; linarith only [eq]
  have smooth := (embedding_smooth a ha).contDiffAt (x:=q)
  have sh : ContDiffAt ℝ ∞ height0 q := contDiffAt_const.add
    (((smooth.fst.add contDiffAt_const).mul contDiffAt_const).div_const _)
  obtain ⟨e',he,g,sg,rep,sec⟩ := A.regular_section h m move
  obtain ⟨d,hd,rfl⟩ : ∃ (d:ℝ) (hd:d^2=1), embed d hd=e' := by
    rcases he with hn|hs
    · exact ⟨1,by norm_num,hn.symm⟩
    · exact ⟨-1,by norm_num,hs.symm⟩
  let b (u : Plane) := embed d hd (g (height0 u))
  have bq : b q=x := by dsimp only [b]; rw [Hx]; exact rep
  have gs : ContDiffAt ℝ ∞ (g ∘ height0) q := (Hx.symm ▸ sg).comp q sh
  have fs : ContDiffAt ℝ ∞ (R.w ∘ b) q := ((forward d hd).contDiffAt.comp q gs).snd
  have nz : R.w (b q)≠0 := bq.symm ▸ (R.regular_iff _).mp move
  let r (u : Plane) := (e u).val.2/R.w (b u)
  have r1 : r q=1 := by change (e q).val.2/R.w (b q)=1; rw [← atx,← bq]; exact div_self nz
  have top : ContDiffAt ℝ ∞ (fun u => (e u).val.2) q := smooth.snd
  have bot : ContDiffAt ℝ ∞ (fun u => R.w (b u)) q := fs
  have rs : ContDiffAt ℝ ∞ r q := (top.mul (bot.inv nz)).congr_of_eventuallyEq
    (Eventually.of_forall fun u => div_eq_mul_inv _ _)
  let T (u : Plane) := (r u).arg/(2*π)
  have ts : ContDiffAt ℝ ∞ T q := (r1.symm ▸ angle_smooth).comp q rs
  have ans := (A.ambientRegular d hd).contDiffAt.comp q (gs.prodMk ts)
  apply ans.congr_of_eventuallyEq
  have tend : Tendsto height0 (𝓝 q) (𝓝 (H x)) := Hx ▸ sh.continuousAt
  filter_upwards [tend.eventually sec,fs.continuousAt.eventually_ne nz] with y hy yn
  change R.w (b y)≠0 at yn
  change H (b y)=height0 y at hy
  have zz : (R.equiv (b y)).val.1=(e y).val.1 := by
    rw [R.height_eq,hy]; dsimp [height0]; field_simp [(sub_pos.mpr R.increasing).ne']; ring
  have len : ‖(e y).val.2‖=‖R.w (b y)‖ := by
    have s := (R.equiv (b y)).property
    rw [zz] at s
    change _^2+‖R.w (b y)‖^2=1 at s
    nlinarith only [s,(e y).property,norm_nonneg (e y).val.2,norm_nonneg (R.w (b y))]
  have unit : ‖r y‖=1 := by change ‖_/R.w _‖=1; rw [norm_div,len,div_self (norm_ne_zero_iff.mpr yn)]
  have eq : R.equiv (A.act (T y) (b y))=e y := by
    rw [R.rotation_eq]; apply Subtype.ext; refine Prod.ext zz ?_
    change phase _*R.w (b y)=(e y).val.2
    rw [turn_arg unit]; exact div_mul_cancel₀ _ yn
  exact congrArg Subtype.val (R.equiv.symm_apply_eq.mpr eq.symm)

theorem polar_inverse (h : A.Potential H) (m : A.SmoothMetric) {v : Mode A} (uses : R.Uses v)
    (a : ℝ) (ha : a^2=1) (q : Plane) (pole : v.PoleAt (R.equiv.symm (embed a ha q))) :
    ContDiffAt ℝ ∞ (fun u => (R.equiv.symm (embed a ha u)).val) q := by
  let x := R.equiv.symm (embed a ha q)
  obtain ⟨j,hj,p,rep,zero,inj⟩ := pole
  let e := embed j hj
  let f := v.fn ∘ e
  let g := R.w ∘ e
  have fz : f p=0 := by change v.fn (embed j hj p)=0; rw [rep,zero]
  obtain ⟨B,bs,bp,eq⟩ := R.polar_longitude h m v uses j hj p fz inj
  have df := ((v.smooth j hj).differentiable (by simp) p).hasFDerivAt
  have prod := (bs.differentiableAt (by simp)).hasFDerivAt.smul df
  have de : HasFDerivAt g (B p • fderiv ℝ f p) p := by
    have prod' := prod.congr_of_eventuallyEq (show g =ᶠ[𝓝 p] fun u => B u • f u from eq)
    change HasFDerivAt g (B p • fderiv ℝ f p+(fderiv ℝ B p).smulRight (f p)) p at prod'
    simpa only [fz,ContinuousLinearMap.smulRight_zero,add_zero] using prod'
  have gi : Injective (fderiv ℝ g p) := by
    rw [de.fderiv]; intro y z eq; exact inj ((smul_right_injective _ bp.ne') eq)
  let E := ((fderiv ℝ g p).toLinearMap.linearEquivOfInjective gi
    (by simp [Plane,Complex.finrank_real_complex])).toContinuousLinearEquiv
  have d : HasFDerivAt g (E : Plane →L[ℝ] ℂ) p := de.differentiableAt.hasFDerivAt
  have gs := ((Complex.ofRealCLM.contDiff.contDiffAt.comp p bs).mul (v.smooth j hj).contDiffAt).congr_of_eventuallyEq eq
  let c := gs.toOpenPartialHomeomorph g d (by simp)
  have cp : p∈c.source := gs.mem_toOpenPartialHomeomorph_source d (by simp)
  have atx : R.equiv (e p)=embed a ha q := by change R.equiv (embed j hj p)=_; rw [rep,R.equiv.apply_symm_apply]
  have ws : (embed a ha q).val.2=g p := congrArg (fun y : Sphere => y.val.2) atx.symm
  have inv : ContDiffAt ℝ ∞ c.symm (g p) := gs.to_localInverse d (by simp)
  have ds := (ws.symm ▸ inv : ContDiffAt ℝ ∞ c.symm (embed a ha q).val.2).comp q
    ((embedding_smooth a ha).contDiffAt (x:=q)).snd
  apply ((embedding_smooth j hj).contDiffAt.comp q ds).congr_of_eventuallyEq
  have op := (CircleIsometry.open_chart j hj).isOpenMap _ c.open_source
  have mem : x∈e '' c.source := ⟨p,cp,rep⟩
  have close := (R.equiv.symm.continuous.comp (CircleIsometry.open_chart a ha).continuous).tendsto q
  filter_upwards [close.eventually (op.mem_nhds mem)] with y hy
  obtain ⟨u,hu,eu⟩ := hy
  change e u=R.equiv.symm (embed a ha y) at eu
  have image : R.equiv (e u)=embed a ha y := by rw [eu,R.equiv.apply_symm_apply]
  have eqw : (embed a ha y).val.2=c u := congrArg (fun z : Sphere => z.val.2) image.symm
  change (R.equiv.symm (embed a ha y)).val=(e (c.symm (embed a ha y).val.2)).val
  rw [eqw,c.left_inv hu,eu]

theorem inverse_smooth (h : A.Potential H) (m : A.SmoothMetric) {v : Mode A} (uses : R.Uses v)
    (reg : ∀ x∈A.flow.moving, v.fn x≠0) (poles : ∀ x∉A.flow.moving, v.PoleAt x) :
    SphereSmooth (fun y => (R.equiv.symm y).val) := by
  have forward := R.forward_smooth h m uses reg poles
  intro a ha; apply contDiff_iff_contDiffAt.mpr; intro q
  by_cases moving : R.equiv.symm (embed a ha q)∈A.flow.moving
  · exact R.regular_inverse h m forward a ha q moving
  · exact R.polar_inverse h m uses a ha q (poles _ moving)

end RotationCoordinate

/-- The native action is smoothly conjugate to ordinary rotations, with
the normalized metric area potential as the height of the conjugacy. -/
theorem SmoothAction.smooth_rotation (A : SmoothAction) (eff : Effective A) (m : A.SmoothMetric) :
    ∃ H, A.Potential H ∧ ∃ R : RotationCoordinate A H,
      SphereSmooth (fun x => (R.equiv x).val) ∧ SphereSmooth (fun y => (R.equiv.symm y).val) := by
  obtain ⟨H,h,R,v,uses,reg,poles⟩ := A.rotation_coordinate eff m
  exact ⟨H,h,R,R.forward_smooth h m uses reg poles,R.inverse_smooth h m uses reg poles⟩

end KerrNewmanAdSMOTS.SphereOrbits
