module
public import KerrNewmanAdSMOTS.ActionPoles

/-! The area-preservation hypothesis in the fixed-point argument follows
from invariance of the metric in arbitrary initial stereographic charts. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.ActionMetric
open Filter Set Real AreaAction
open PoleTensors (Plane Tensor ex ey)
open scoped Topology ContDiff

def det (g : Tensor) := g ex ex*g ey ey-g ex ey*g ey ex
def density (g : Tensor) := sqrt (det g)
def orientation (L : Plane →L[ℝ] Plane) := wedge (L ex) (L ey)

private theorem linear_coords {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Plane →L[ℝ] F) (x : Plane) : L x=x.1 • L ex + x.2 • L ey := by
  have eq : x=x.1 • ex+x.2 • ey := by ext <;> simp [ex,ey]
  exact (congrArg L eq).trans (by rw [map_add,map_smul,map_smul])

theorem signed_wedge (L : Plane →L[ℝ] Plane) (u v : Plane) :
    wedge (L u) (L v)=orientation L*wedge u v := by
  rw [linear_coords L u,linear_coords L v]
  simp only [orientation,wedge_eval,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

private theorem gram (g : Tensor) (u v : Plane) :
    g u u*g v v-g u v*g v u=det g*(wedge u v)^2 := by
  have expand (a b : Plane) : g a b=a.1*(b.1*g ex ex+b.2*g ex ey)+a.2*(b.1*g ey ex+b.2*g ey ey) := by
    rw [linear_coords g a,add_apply,smul_apply,smul_apply,linear_coords (g ex) b,linear_coords (g ey) b]; rfl
  rw [expand u u,expand v v,expand u v,expand v u]; unfold det; rw [wedge_eval]; ring

theorem area_change (g h : Tensor) (L : Plane →L[ℝ] Plane)
    (pull : ∀ u v, g u v=h (L u) (L v)) (pos : 0≤det h) :
    density g=density h*|orientation L| := by
  have d : det g=det h*(orientation L)^2 := by
    change g ex ex*g ey ey-g ex ey*g ey ex=_
    simp only [pull]; exact gram _ _ _
  simp only [density,d,sqrt_mul pos,sqrt_sq_eq_abs]

structure Disk where
  q : Plane → Tensor
  regular : Differentiable ℝ q
  determinant_pos : ∀ p, 0<det (q p)

namespace Disk
variable (D : Disk)
private theorem density_diff : Differentiable ℝ (fun p => density (D.q p)) := by
  have h (a b : Plane) := (D.regular.clm_apply (differentiable_const a)).clm_apply (differentiable_const b)
  exact (((h ex ex).mul (h ey ey)).sub ((h ex ey).mul (h ey ex))).sqrt (fun p => (D.determinant_pos p).ne')

/-- A local action preserving the induced metric gives an area-preserving
chart in the sense used to derive the closed Hamiltonian form. -/
def actionChart (F : Space → Plane) (regular : ∀ p, ContDiffAt ℝ 2 F (0,p))
    (initial : ∀ p, F (0,p)=p)
    (isometry : ∀ p : Plane, ∀ᶠ t in 𝓝 (0:ℝ), ∀ u v : Plane,
      D.q p u v=D.q (F (t,p)) (jac F (t,p) (spatial u)) (jac F (t,p) (spatial v))) : Chart where
  flow := F
  reg := regular
  atZero := initial
  density := fun p => density (D.q p)
  densityReg := by exact D.density_diff
  positive p := sqrt_pos.mpr (D.determinant_pos p)
  preserves p u v := by
    let J (t : ℝ) := (fderiv ℝ F (t,p)).comp zeroTime
    have zero (w : Plane) : J 0 w=w := by
      have h := ((regular p).differentiableAt (by decide)).hasFDerivAt.comp p zeroTime.hasFDerivAt
      rw [show F ∘ Prod.mk (0:ℝ)=id from funext initial] at h
      exact congrArg (fun M : Plane →L[ℝ] Plane => M w) (h.unique (hasFDerivAt_id p))
    have central : orientation (J 0)=1 := by simp [orientation,zero,wedge_eval,ex,ey]
    have line : ContinuousAt (fun t : ℝ => (t,p)) 0 := (continuous_id.prodMk continuous_const).continuousAt
    have raw : ContinuousAt (fderiv ℝ F) ((fun t : ℝ => (t,p)) 0) :=
      ((regular p).fderiv_right (by decide : 1+1 ≤ (2:ℕ∞ω))).continuousAt
    have jacReg : ContinuousAt (fun t : ℝ => fderiv ℝ F (t,p)) 0 := raw.comp (f:=fun t : ℝ => (t,p)) (x:=0) line
    have dc : ContinuousAt J 0 := jacReg.clm_comp (continuousAt_const (y:=zeroTime))
    have o : ContinuousAt (fun t => orientation (J t)) 0 :=
      (wedge.continuous.continuousAt.comp (dc.clm_apply continuousAt_const)).clm_apply (dc.clm_apply continuousAt_const)
    filter_upwards [isometry p,continuousAt_const.eventually_lt o (show 0<orientation (J 0) by rw [central]; norm_num)]
      with t iso positive
    have changeArea := area_change (D.q p) (D.q (F (t,p))) (J t) iso (D.determinant_pos _).le
    rw [abs_of_pos positive] at changeArea
    change density (D.q (F (t,p)))*wedge (J t u) (J t v)=density (D.q p)*wedge u v
    rw [signed_wedge,← mul_assoc,← changeArea]

end Disk

theorem inversion_orientation {p : Plane} (hp : p≠0) :
    orientation (fderiv ℝ SphereAtlas.inversion p)= -(RotationAtlas.q p)⁻¹^2 := by
  let X := fstL; let Y := sndL
  have hx := X.hasFDerivAt (x:=p); have hy := Y.hasFDerivAt (x:=p)
  have d := (hx.mul hx).add (hy.mul hy)
  have nz : X p*X p+Y p*Y p≠0 := by
    change p.1*p.1+p.2*p.2≠0
    simpa only [RotationAtlas.q,pow_two] using (RotationAtlas.q_pos hp).ne'
  have hi := (hasDerivAt_inv nz).hasFDerivAt.comp p d
  have der := (hx.mul hi).prodMk (hy.mul hi)
  have e : SphereAtlas.inversion = fun z => (X z*(X z*X z+Y z*Y z)⁻¹,Y z*(X z*X z+Y z*Y z)⁻¹) := by
    funext z; simp [SphereAtlas.inversion,X,Y,fstL,sndL,pow_two,div_eq_mul_inv]
  simp only [Pi.mul_apply,Pi.add_apply,Function.comp_apply] at der
  unfold orientation; rw [e,der.fderiv]
  have qne : p.1*p.1+p.2*p.2≠0 := nz
  simp [wedge_eval,X,Y,fstL,sndL,ex,ey,RotationAtlas.q,pow_two]
  generalize he : p.1*p.1+p.2*p.2=z at qne ⊢
  field_simp [qne]
  rw [← he]; ring

theorem signed_overlap (plus minus : Disk)
    (overlap : ∀ p : Plane, p≠0 → ∀ u v, minus.q p u v=plus.q (SphereAtlas.inversion p)
      (fderiv ℝ SphereAtlas.inversion p u) (fderiv ℝ SphereAtlas.inversion p v))
    {p : Plane} (hp : p≠0) (u v : Plane) :
    density (plus.q (SphereAtlas.inversion p))*wedge
      (fderiv ℝ SphereAtlas.inversion p u) (fderiv ℝ SphereAtlas.inversion p v)=
      -(density (minus.q p)*wedge u v) := by
  have eq := area_change (minus.q p) (plus.q (SphereAtlas.inversion p)) _ (overlap p hp)
    (plus.determinant_pos _).le
  rw [inversion_orientation hp,abs_neg,abs_of_nonneg (sq_nonneg _)] at eq
  rw [signed_wedge,inversion_orientation hp,eq]; ring

open AxialSphere RotationAtlas SpherePotential

def localAction (F : ℝ → Sphere → Sphere) (a : ℝ) (ha : a^2=1) (z : Space) :=
  coords a (F z.1 (embed a ha z.2))

/-- A single action on the sphere preserving a smooth positive metric.
All regularity conditions are given in the initial stereographic charts,
which can be unrelated to the axis of the action. -/
structure IsometricAction where
  act : ℝ → Sphere → Sphere
  identity : ∀ p, act 0 p=p
  add : ∀ t s p, act (t+s) p=act t (act s p)
  continuousTime : ∀ p, ContinuousAt (fun t => act t p) 0
  regular : ∀ a ha p, ContDiffAt ℝ 2 (localAction act a ha) (0,p)
  spatialDiff : ∀ a ha t, Differentiable ℝ (fun x => (act t (embed a ha x)).val)
  plus : Disk
  minus : Disk
  overlap : ∀ p : Plane, p≠0 → ∀ u v, minus.q p u v=plus.q (SphereAtlas.inversion p)
      (fderiv ℝ SphereAtlas.inversion p u) (fderiv ℝ SphereAtlas.inversion p v)
  isometry : ∀ a (ha : a^2=1) (p : Plane), let D := if a=1 then plus else minus
    let F := localAction act a ha
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ u v : Plane, D.q p u v=D.q (F (t,p)) (jac F (t,p) (spatial u)) (jac F (t,p) (spatial v))

namespace IsometricAction
variable (A : IsometricAction)
theorem initial (a : ℝ) (ha : a^2=1) (p : Plane) : localAction A.act a ha (0,p)=p := by
  simp [localAction,A.identity,left_inv]

theorem germ (a : ℝ) (ha : a^2=1) (p : Plane) :
    (fun t : ℝ => embed a ha (localAction A.act a ha (t,p))) =ᶠ[𝓝 0] fun t => A.act t (embed a ha p) := by
  have op : IsOpen (domain a) := isOpen_lt continuous_const
    (continuous_const.add (continuous_const.mul (continuous_fst.comp continuous_subtype_val)))
  have inside : A.act 0 (embed a ha p)∈domain a := by
    rw [A.identity]; change 0<1+a*(embed a ha p).val.1
    rw [denom]; exact div_pos (by norm_num) (by linarith [q_nonneg p])
  exact ((A.continuousTime _).tendsto.eventually (op.mem_nhds inside)).mono
    (fun t ht => right_inv a ha _ ht)

def areaAction : ActionPoles.Action := by
  let hN : (1:ℝ)^2=1 := by norm_num
  let hS : (-1:ℝ)^2=1 := by norm_num
  let n := A.plus.actionChart (localAction A.act 1 hN) (A.regular _ _) (A.initial _ _)
    (fun p => by simpa only [ite_true] using A.isometry 1 hN p)
  let s := A.minus.actionChart (localAction A.act (-1) hS) (A.regular _ _) (A.initial _ _)
    (fun p => by simpa only [show (-1:ℝ)≠1 by norm_num,ite_false] using A.isometry (-1) hS p)
  exact {
    act := A.act, identity := A.identity, add := A.add, plus := n, minus := s
    plusGerm := A.germ 1 hN, minusGerm := A.germ (-1) hS
    plusDiff := A.spatialDiff 1 hN, minusDiff := A.spatialDiff (-1) hS
    orientedArea := fun _ hp => signed_overlap _ _ A.overlap hp }


theorem fixed_points (active : ∃ t p, A.act t p≠p) :
    ∃ a b : Sphere, a≠b ∧ (∀ t, A.act t a=a) ∧ (∀ t, A.act t b=b) :=
  A.areaAction.fixed_points active

end IsometricAction
end KerrNewmanAdSMOTS.ActionMetric

