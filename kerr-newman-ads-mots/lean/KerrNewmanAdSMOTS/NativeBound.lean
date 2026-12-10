module
public import KerrNewmanAdSMOTS.NativeHorizon

/-! The inequality with data supplied on the original action sphere. Its
remaining geometric interface is the identification of local embedded
deformations with the meridian and azimuth at a regular latitude. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.SphereOrbits
open Set Function AxialSphere RotationAtlas SphereHorizon EmbeddedTube AmbientSources
open scoped ContDiff

structure NativeScalar (A : SmoothAction) where
  fn : Sphere → ℝ
  smooth : SphereSmooth fn
  invariant : ∀ t x, fn (A.act t x)=fn x

structure NativeData (A : SmoothAction) where
  metric : A.SmoothMetric
  riemannian : Riemannian A
  connection : NativeForm A
  electric : NativeScalar A
  magnetic : NativeScalar A
  matter : NativeScalar A
  energy : ∀ x, 0≤matter.fn x
  Λ : ℝ

structure Adaptation (A : SmoothAction) where
  potential : Sphere → ℝ
  area_potential : A.Potential potential
  rotation : RotationCoordinate A potential
  forward : SphereSmooth (fun x => (rotation.equiv x).val)
  inverse : SphereSmooth (fun x => (rotation.equiv.symm x).val)

namespace NativeData
variable {A : SmoothAction} (D : NativeData A)

def adaptation (eff : Effective A) : Adaptation A := by
  let ex := A.smooth_rotation eff D.metric
  let H := ex.choose
  let R := ex.choose_spec.2.choose
  exact ⟨H,ex.choose_spec.1,R,ex.choose_spec.2.choose_spec.1,ex.choose_spec.2.choose_spec.2⟩

variable (C : Adaptation A)

def scalar (v : NativeScalar A) := C.rotation.transport_scalar v.fn v.smooth v.invariant C.inverse

def horizon : SphereHorizon.Data where
  metric := C.rotation.metric D.metric D.connection D.riemannian C.forward C.inverse
  form := C.rotation.form D.metric D.connection D.riemannian C.forward C.inverse
  electric := scalar C D.electric
  magnetic := scalar C D.magnetic
  matter := scalar C D.matter
  Λ := D.Λ
  energy y := D.energy (C.rotation.equiv.symm y)

/-- The original point on the meridian corresponding to normalized area x. -/
def point (x : ℝ) (hx : x∈Ioo (-1:ℝ) 1) : Sphere :=
  C.rotation.equiv.symm (sectionPoint ⟨(D.horizon C).polar.heightOfArea x,
    (D.horizon C).polar.inverse_maps.1 (Ioo_subset_Icc_self hx)⟩)

theorem at_point (v : NativeScalar A) {x : ℝ} (hx : x∈Ioo (-1:ℝ) 1) :
    (scalar C v).rep ((D.horizon C).polar.heightOfArea x)=v.fn (D.point C x hx) := by
  let p := D.point C x hx
  have ht : (height (C.rotation.equiv p)).val=(D.horizon C).polar.heightOfArea x := by
    dsimp only [p,point]; rw [C.rotation.equiv.apply_symm_apply]; rfl
  rw [← ht]; exact C.rotation.scalar_value v.fn v.smooth v.invariant C.inverse p

/-- A spacetime chart comes with the two physical field evaluations and the
matter stress at its center, as measured on the original horizon. -/
structure Cut (v : NativeScalar A) (x : ℝ) (hx : x∈Ioo (-1:ℝ) 1) (S : EmbeddedTube.Surface)
    (E : Equations S.ambient D.Λ) : Prop extends EmbeddedBound.Geometry (D.horizon C) (scalar C v) x S where
  electric : D.electric.fn (D.point C x hx)=E.maxwell (S.X 0) (S.k 0) (S.l 0)
  magnetic : D.magnetic.fn (D.point C x hx)=E.maxwell (S.X 0) (vec S.X 2 0) (vec S.X 3 0)
  matter : D.matter.fn (D.point C x hx)=8*Real.pi*E.matter (S.X 0) (S.k 0) (S.l 0)

theorem negative_lambda_bound (eff : Effective A) (hΛ : D.Λ<0) (v : NativeScalar A)
    (pos : ∀ x, 0<v.fn x)
    (cuts : ∀ x (hx : x∈Ioo (-1:ℝ) 1), ∃ (S : EmbeddedTube.Surface) (E : Equations S.ambient D.Λ),
      D.Cut (D.adaptation eff) v x hx S E) :
    let P := D.horizon (D.adaptation eff)
    let Q2 := (P.charge P.electric.rep)^2+(P.charge P.magnetic.rep)^2
    (8*Real.pi*P.spin)^2+(4*Real.pi*Q2)^2 ≤ P.area^2*(1-D.Λ*P.area/(4*Real.pi))*
      (1-D.Λ*P.area/(12*Real.pi))-(2/3:ℝ)*D.Λ*P.area^2*Q2 := by
  let C := D.adaptation eff
  apply AmbientSources.negative_lambda_bound (D.horizon C) hΛ (scalar C v)
    (fun y => pos (C.rotation.equiv.symm y))
  intro x hx
  obtain ⟨S,E,cut⟩ := cuts x hx
  exact ⟨S,E,cut.toGeometry,(D.at_point C D.electric hx).trans cut.electric,
    (D.at_point C D.magnetic hx).trans cut.magnetic,(D.at_point C D.matter hx).trans cut.matter⟩

end NativeData
end KerrNewmanAdSMOTS.SphereOrbits
