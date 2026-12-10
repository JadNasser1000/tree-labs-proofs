module
public import KerrNewmanAdSMOTS.SpherePoleChart
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! At either pole of an effective circle action, an actual complex coordinate
intertwines the tangent action with rotation through one turn per period. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.SphereOrbits
open Filter Set Function Topology RotationAtlas AxialSphere ActionMetric Complex Real
open PoleTensors (Plane ex ey)
open scoped ContDiff Topology

def Effective (A : SmoothAction) := ∀ t : ℝ, A.act t=id → ∃ j : ℤ, (j:ℝ)=t

namespace Pole
variable {A : SmoothAction} (P : Pole A) (eff : Effective A)

theorem rational_kernel (r : ℚ) (h : P.tangent r=1) : A.act r=id := by
  have period : (r.den:ℝ)*(r:ℝ)=r.num := by rw [Rat.cast_def]; field_simp
  exact A.native.finite_jet_rigidity P.a P.sign r P.p r.den_pos period (P.fixed _) h

private theorem half_square : P.tangent (1/2)^2=1 := by
  have eq := P.tangent_add (1/2) (1/2)
  rw [show (1/2:ℝ)+1/2=1 by norm_num] at eq
  rw [pow_two]; change (P.tangent (1/2)).comp _=_
  rw [← eq,show P.tangent 1=P.tangent 0 by simpa using P.tangent_periodic 0,P.tangent_zero]

private theorem quarter_square : P.tangent (1/4)^2=P.tangent (1/2) := by
  rw [pow_two]; change (P.tangent _).comp _=_
  rw [← P.tangent_add]; norm_num

include eff in
private theorem half_negative : P.tangent (1/2) = -1 := by
  let L := P.tangent (1/2)
  have ne : L≠1 := by
    intro e
    obtain ⟨j,hj⟩ := eff _ (P.rational_kernel (1/2) (by norm_num; exact e))
    norm_num at hj
    have : 2*j=1 := by exact_mod_cast (show (2:ℝ)*j=1 by linarith)
    omega
  have pos : 0≤orientation L := by
    change 0≤orientation (P.tangent (1/2))
    rw [← P.quarter_square,SmoothCircle.oriented_pow]; exact sq_nonneg _
  have o1 : orientation L=1 := (pow_eq_one_iff_of_nonneg pos (by decide : 2≠0)).mp (by
    rw [← SmoothCircle.oriented_pow,P.half_square]; simp [orientation,AreaAction.wedge_eval,ex,ey])
  have trivial (w : Plane) (hw : L w=w) : w=0 := by
    by_contra nz
    exact ne (ActionRigidity.linear_identity L (by decide : 0<2) P.half_square nz hw
      (fun u v => by rw [signed_wedge,o1,one_mul]))
  apply ContinuousLinearMap.ext; intro v
  have sq : L (L v)=v := congrArg (fun M : Plane →L[ℝ] Plane => M v) P.half_square
  exact eq_neg_of_add_eq_zero_left (trivial (L v+v) (by rw [map_add,sq,add_comm]))

private abbrev J := P.tangent (1/4)

include eff in
private theorem complex_structure (v : Plane) : P.J (P.J v)= -v := by
  have eq := P.quarter_square.trans (P.half_negative eff)
  exact congrArg (fun M : Plane →L[ℝ] Plane => M v) eq

private def basisMap : ℂ →L[ℝ] Plane :=
  Complex.reCLM.smulRight ex+Complex.imCLM.smulRight (P.J ex)

include eff in
private theorem basis_injective : Injective P.basisMap := by
  have nz : (P.J ex).2≠0 := by
    intro z
    have de : P.J ex=(P.J ex).1 • ex := Prod.ext (by simp [ex]) (by simpa [ex] using z)
    have yy := P.complex_structure eff ex
    have j2 := congrArg P.J de
    rw [yy,map_smul] at j2
    have scalar := congrArg Prod.fst j2.symm
    change (P.J ex).1*(P.J ex).1= -1 at scalar
    nlinarith [sq_nonneg (P.J ex).1]
  apply (injective_iff_map_eq_zero _).mpr
  intro z eq
  have x := congrArg Prod.fst eq
  have y := congrArg Prod.snd eq
  change z.re*1+z.im*(P.J ex).1=0 at x
  change z.re*0+z.im*(P.J ex).2=0 at y
  have im : z.im=0 := (mul_eq_zero.mp (by simpa using y : z.im*(P.J ex).2=0)).resolve_right nz
  exact Complex.ext (by simpa [im] using x) im

private def basis := (P.basisMap.toLinearMap.linearEquivOfInjective (P.basis_injective eff)
  (by simp [Plane,Complex.finrank_real_complex])).toContinuousLinearEquiv

private theorem basis_one : P.basis eff 1=ex := by
  change (1:ℂ).re • ex+(1:ℂ).im • P.J ex=_; simp

private theorem basis_I (z : ℂ) : P.basis eff (Complex.I*z)=P.J (P.basis eff z) := by
  change (Complex.I*z).re • ex+(Complex.I*z).im • P.J ex=P.J (z.re • ex+z.im • P.J ex)
  simp only [Complex.mul_re,Complex.I_re,zero_mul,Complex.I_im,one_mul,zero_sub,Complex.mul_im,
    zero_add,map_add,map_smul,P.complex_structure eff,smul_neg,neg_smul]; abel

private def character (t : ℝ) := (P.basis eff).symm (P.tangent t ex)
private theorem character_smooth : ContDiff ℝ ∞ (P.character eff) :=
  (P.basis eff).symm.contDiff.comp (P.tangent_smooth.clm_apply contDiff_const)

private theorem acts (t : ℝ) (z : ℂ) : P.tangent t (P.basis eff z)=P.basis eff (P.character eff t*z) := by
  let u := P.character eff t
  have comm : (P.tangent t).comp P.J=P.J.comp (P.tangent t) := by
    rw [← P.tangent_add,← P.tangent_add,add_comm]
  have be : P.basis eff u=P.tangent t ex := (P.basis eff).apply_symm_apply _
  have prod : u*z=z.re • u+z.im • (Complex.I*u) := by
    rw [Complex.real_smul,Complex.real_smul]
    calc
      u*z=u*((z.re:ℂ)+(z.im:ℂ)*Complex.I) := by rw [Complex.re_add_im]
      _ = _ := by ring
  change P.tangent t (z.re • ex+z.im • P.J ex)=P.basis eff (u*z)
  rw [prod,map_add,map_smul,map_smul,map_add,map_smul,map_smul,P.basis_I,be]
  exact congrArg (_+·) (congrArg (z.im • ·) (congrArg (fun M : Plane →L[ℝ] Plane => M ex) comm))

private theorem char_add (t s : ℝ) : P.character eff (t+s)=P.character eff t*P.character eff s := by
  apply (P.basis eff).injective
  rw [← P.acts]
  simp only [character,ContinuousLinearEquiv.apply_symm_apply,P.tangent_add,ContinuousLinearMap.comp_apply]

private theorem char_zero : P.character eff 0=1 := by
  apply (P.basis eff).injective
  simp only [character,ContinuousLinearEquiv.apply_symm_apply,P.tangent_zero,one_apply_eq_self,P.basis_one]

private theorem exp_character {u : ℝ → ℂ} (smooth : Differentiable ℝ u)
    (add : ∀ t s, u (t+s)=u t*u s) (zero : u 0=1) :
    ∀ t : ℝ, u t=Complex.exp ((t:ℂ)*deriv u 0) := by
  let k := deriv u 0
  have rate (t : ℝ) : HasDerivAt u (u t*k) t := by
    have hd := (smooth 0).hasDerivAt.const_mul (u t)
    have same : (fun s : ℝ => u t*u s)=fun s => u (t+s) := funext (fun s => (add t s).symm)
    rw [same] at hd
    have shifted : HasDerivAt (fun s => u (t+s)) (u t*k) (t-t) := by rw [sub_self]; exact hd
    simpa only [add_sub_cancel] using shifted.comp_sub_const t t
  let v (t : ℝ) := u t*Complex.exp (-((t:ℂ)*k))
  have dv (t : ℝ) : HasDerivAt v 0 t := by
    have ds : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    exact ((rate t).mul ((ds.mul_const k).neg.cexp)).congr_deriv (by ring)
  intro t
  have e := is_const_of_deriv_eq_zero (fun s => (dv s).differentiableAt) (fun s => (dv s).deriv) t 0
  dsimp only [v] at e
  rw [Complex.exp_neg,zero] at e
  simpa [mul_inv_eq_iff_eq_mul₀ (Complex.exp_ne_zero _)] using e

include eff in
/-- In each native pole chart the angular frequency is one in absolute
value when the supplied period is primitive. -/
theorem rotation_basis : ∃ B : ℂ ≃L[ℝ] Plane, ∃ n : ℤ, (n=1 ∨ n= -1) ∧
    ∀ (t : ℝ) (z : ℂ), P.tangent t (B z)=B (Complex.exp ((t:ℂ)*n*(2*Real.pi*Complex.I))*z) := by
  let u := P.character eff
  have form := exp_character ((P.character_smooth eff).differentiable (by simp)) (P.char_add eff) (P.char_zero eff)
  have u1 : u 1=1 := by
    have eq : P.tangent 1=P.tangent 0 := by simpa using P.tangent_periodic 0
    change (P.basis eff).symm (P.tangent 1 ex)=1; rw [eq]; exact P.char_zero eff
  have period : Complex.exp (deriv u 0)=1 := by simpa [u] using (form 1).symm.trans u1
  obtain ⟨n,rate⟩ := Complex.exp_eq_one_iff.mp period
  have all (t : ℝ) (z : ℂ) : P.tangent t (P.basis eff z)=
      P.basis eff (Complex.exp ((t:ℂ)*n*(2*Real.pi*Complex.I))*z) := by
    rw [P.acts,form]
    change P.basis eff (Complex.exp ((t:ℂ)*deriv u 0)*z)=_
    simp only [rate,mul_assoc]
  have kernel (r : ℚ) (e : Complex.exp (((r:ℝ):ℂ)*n*(2*Real.pi*Complex.I))=1) : ∃ j : ℤ, (j:ℝ)=r := by
    apply eff
    apply P.rational_kernel
    apply ContinuousLinearMap.ext; intro v
    obtain ⟨z,rfl⟩ := (P.basis eff).surjective v
    rw [all,e,one_mul]; rfl
  have nz : n≠0 := by
    rintro rfl
    obtain ⟨j,ej⟩ := kernel (1/2) (by simp)
    norm_num at ej
    have : 2*j=1 := by exact_mod_cast (show (2:ℝ)*j=1 by linarith)
    omega
  obtain ⟨j,ej⟩ := kernel ((n:ℚ)⁻¹) (by
    push_cast
    rw [inv_mul_cancel₀ (by exact_mod_cast nz : (n:ℂ)≠0),one_mul]
    exact Complex.exp_two_pi_mul_I)
  have unit : n*j=1 := by
    have rn : (n:ℝ)≠0 := by exact_mod_cast nz
    exact_mod_cast (show (n:ℝ)*j=1 by rw [ej]; push_cast; exact mul_inv_cancel₀ rn)
  exact ⟨P.basis eff,n,Int.eq_one_or_neg_one_of_mul_eq_one unit,all⟩

private def turn (t : ℝ) := Complex.exp ((t:ℂ)*(2*Real.pi*Complex.I))

include eff in
theorem positive_basis : ∃ B : ℂ ≃L[ℝ] Plane, ∀ (t : ℝ) z, P.tangent t (B z)=B (Complex.exp ((t:ℂ)*(2*Real.pi*Complex.I))*z) := by
  obtain ⟨B,n,sign,rot⟩ := P.rotation_basis eff
  rcases sign with rfl|rfl
  · exact ⟨B,fun t z => by simpa [turn] using rot t z⟩
  · refine ⟨Complex.conjCLE.trans B,fun t z => ?_⟩
    change P.tangent t (B ((starRingEnd ℂ) z))=B ((starRingEnd ℂ) (turn t*z))
    rw [rot,map_mul (starRingEnd ℂ)]
    apply congrArg (fun v : ℂ => B (v*((starRingEnd ℂ) z)))
    unfold turn; rw [← Complex.exp_conj]
    apply congrArg Complex.exp
    simp; ring_nf; left; exact (map_ofNat (starRingEnd ℂ) 2).symm

include eff in
/-- In these coordinates the action on the surface itself is ordinary complex
rotation. The stereographic chart before the change can have an arbitrary axis. -/
theorem standard_chart : ∃ c : OpenPartialHomeomorph Plane ℂ, P.p∈c.source ∧ c P.p=0 ∧
    ContDiff ℝ ∞ c ∧ ContDiffAt ℝ ∞ c.symm 0 ∧ ∀ t x,
      A.act t (embed P.a P.sign x)∈domain P.a →
      c (localAction A.act P.a P.sign (t,x))=Complex.exp ((t:ℂ)*(2*Real.pi*Complex.I))*c x := by
  obtain ⟨B,rot⟩ := P.positive_basis eff
  obtain ⟨f,source,origin,reg,inv,act⟩ := P.local_chart
  let c := f.trans B.symm.toHomeomorph.toOpenPartialHomeomorph
  refine ⟨c,⟨source,trivial⟩,?_,B.symm.contDiff.comp reg,?_,?_⟩
  · change B.symm (f P.p)=0; rw [origin,map_zero]
  · change ContDiffAt ℝ ∞ (f.symm ∘ B) 0
    exact (show ContDiffAt ℝ ∞ f.symm (B 0) by rw [map_zero]; exact inv).comp 0 B.contDiff.contDiffAt
  · intro t x inside
    apply B.injective
    change B (B.symm (f _))=B (turn t*B.symm (f x))
    rw [B.apply_symm_apply,act t x inside,turn,← rot,B.apply_symm_apply]

end Pole
end KerrNewmanAdSMOTS.SphereOrbits
