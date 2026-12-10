module
public import KerrNewmanAdSMOTS.NativeSpacetime

/-! Hennig's negative-cosmological-constant inequality for the chartwise
Einstein--Maxwell, axisymmetric, past-null-stable spherical horizon. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.SphereOrbits
open Real Set Filter Function AxialSphere SphereHorizon TubeDifferential EmbeddedTube AmbientSources LatitudePatch
open scoped Topology ContDiff

namespace SpacetimeDisk
variable {A : SmoothAction} {D : NativeData A} {v : NativeScalar A} (C : Adaptation A)
    (x : ℝ) (hx : x∈Ioo (-1:ℝ) 1) (B : SpacetimeDisk D v (center (D:=D) C x))
    (pos : ∀ s, 0<v.fn s)

theorem source_cut :
    let Q := D.horizon C; let s := NativeData.scalar C v
    let pp : ∀ p, 0<s.fn p := fun p => pos (C.rotation.equiv.symm p)
    let S := (adapted C x B).tube hx s pp
    EmbeddedBound.Cut Q s x S := by
  let Q := D.horizon C
  let N := patch Q x
  let y := center (D:=D) C x
  let s := NativeData.scalar C v
  have pp : ∀ p, 0<s.fn p := fun p => pos (C.rotation.equiv.symm p)
  let b := adapted C x B
  let S := b.tube hx s pp
  let z := Q.polar.heightOfArea x
  let q := RotationAtlas.coords B.a y
  have stable := b.stability hx s pp (stable_adaptation C x B)
  refine ⟨b.compatible hx s pp stable.1 stable.2,0,0,0,0,?_⟩
  have eqp : C.rotation.equiv y=RotationAtlas.embed 1 (by norm_num) (N 0) := C.rotation.equiv.apply_symm_apply _
  have f0 : (affine Q x 0).1=x := by simp [affine,TubeBound.coord]
  have hz : (height (C.rotation.equiv y)).val=z := by
    rw [eqp,height_patch (by rw [f0]; exact hx),f0]
  have rep (w : NativeScalar A) : (NativeData.scalar C w).rep z=w.fn y := by
    rw [← hz]; exact C.rotation.scalar_value w.fn w.smooth w.invariant C.inverse y
  let f := nativeChart C x B ∘ N
  have reg : ContDiffAt ℝ ∞ f 0 := (coord_smooth C x B).comp 0 (patch_smooth Q hx)
  have db : DifferentiableAt ℝ B.X (f 0) := B.surfaceReg.differentiableAt (by decide)
  have chain (i : Nat) : vec S.X i 0=fderiv ℝ B.X q (fderiv ℝ f 0 (axis i)) := by
    change fderiv ℝ (B.X ∘ f) 0 _=_
    rw [fderiv_comp _ db (reg.differentiableAt (by simp))]; rfl
  have meas (i j : Nat) : S.ambient (S.X 0) (vec S.X i 0) (vec S.X j 0)=
      (originalDisk A B.a).q q (fderiv ℝ f 0 (axis i)) (fderiv ℝ f 0 (axis j)) := by
    rw [chain,chain]; exact B.metric.self_of_nhds _ _
  have ind := S.induced.self_of_nhds
  simp only [map_zero,Pi.zero_apply,S.profileUnit,inv_one,meas] at ind
  have mag := B.magnetic _ _ ind.1 ind.2.1 ind.2.2
  have src := AmbientSources.normal_source_at S D.Λ B.equations
  change _=Q.Λ+HorizonFrame.stressKL (HorizonFrame.field (Q.electric.rep z) (Q.magnetic.rep z) 0 0 0 0)+Q.matter.rep z
  rw [HorizonFrame.maxwell_normal]
  have electric : Q.electric.rep z=B.equations.maxwell (S.k 0) (S.l 0) :=
    (rep D.electric).trans B.electric
  have matter : Q.matter.rep z=8*π*B.equations.matter (S.k 0) (S.l 0) :=
    (rep D.matter).trans B.matter
  have magnetic : (Q.magnetic.rep z)^2=
      (B.equations.maxwell (vec S.X 2 0) (vec S.X 3 0))^2 := by
    rw [chain,chain]
    exact (congrArg (fun t : ℝ => t^2) (rep D.magnetic)).trans mag
  change TubeCurvature.normalEinstein S.metric.d S.metric.e=D.Λ+(_+_)+_
  rw [electric,magnetic,matter,src]; ring

end SpacetimeDisk

/-- The native horizon and local spacetime data imply the sharp inequality.
An effective isometric action and smooth physical fields are given in arbitrary
initial sphere charts. Each spacetime disk supplies its ambient metric,
embedding, normalized physical normals, stress tensors and geometric stability.
All adapted coordinates and all compatible deformations are constructed. -/
theorem horizon_inequality {A : SmoothAction} (D : NativeData A) (eff : Effective A)
    (hΛ : D.Λ*(D.horizon (D.adaptation eff)).area<4*π)
    (v : NativeScalar A) (pos : ∀ y, 0<v.fn y) (space : ∀ y, Nonempty (SpacetimeDisk D v y)) :
    let Q := D.horizon (D.adaptation eff)
    let Q2 := (Q.charge Q.electric.rep)^2+(Q.charge Q.magnetic.rep)^2
    (8*π*Q.spin)^2+(4*π*Q2)^2 ≤ Q.area^2*(1-D.Λ*Q.area/(4*π))*
      (1-D.Λ*Q.area/(12*π))-(2/3:ℝ)*D.Λ*Q.area^2*Q2 := by
  let C := D.adaptation eff
  let s := NativeData.scalar C v
  have pp : ∀ p, 0<s.fn p := fun p => pos (C.rotation.equiv.symm p)
  apply EmbeddedBound.physical_bound (D.horizon C) s pp _ hΛ
  intro x hx
  obtain ⟨B⟩ := space (SpacetimeDisk.center (D:=D) C x)
  exact ⟨(SpacetimeDisk.adapted C x B).tube hx s pp,SpacetimeDisk.source_cut C x hx B pos⟩

/-- At negative cosmological constant the area restriction is automatic. -/
theorem hennig_negative_lambda {A : SmoothAction} (D : NativeData A) (eff : Effective A) (hΛ : D.Λ<0)
    (v : NativeScalar A) (pos : ∀ y, 0<v.fn y) (space : ∀ y, Nonempty (SpacetimeDisk D v y)) :
    let Q := D.horizon (D.adaptation eff)
    let Q2 := (Q.charge Q.electric.rep)^2+(Q.charge Q.magnetic.rep)^2
    (8*π*Q.spin)^2+(4*π*Q2)^2 ≤ Q.area^2*(1-D.Λ*Q.area/(4*π))*
      (1-D.Λ*Q.area/(12*π))-(2/3:ℝ)*D.Λ*Q.area^2*Q2 := by
  let Q := D.horizon (D.adaptation eff)
  have areaPos : 0<Q.area := by rw [Q.area_eq]; exact mul_pos (mul_pos (by norm_num) pi_pos) Q.polar.radiusSq_pos
  exact horizon_inequality D eff ((mul_neg_of_neg_of_pos hΛ areaPos).trans (by positivity)) v pos space

/-- Factoring the spin-independent quadratic gives the charge-only bound in
the same physical normalization. -/
theorem horizon_charge_bound {A : SmoothAction} (D : NativeData A) (eff : Effective A)
    (hΛ : D.Λ*(D.horizon (D.adaptation eff)).area<4*π)
    (v : NativeScalar A) (pos : ∀ y, 0<v.fn y) (space : ∀ y, Nonempty (SpacetimeDisk D v y)) :
    let Q := D.horizon (D.adaptation eff)
    let Q2 := (Q.charge Q.electric.rep)^2+(Q.charge Q.magnetic.rep)^2
    4*π*Q2 ≤ Q.area*(1-D.Λ*Q.area/(4*π)) := by
  let Q := D.horizon (D.adaptation eff)
  let Q2 := (Q.charge Q.electric.rep)^2+(Q.charge Q.magnetic.rep)^2
  have b := horizon_inequality D eff hΛ v pos space
  change (8*π*Q.spin)^2+(4*π*Q2)^2 ≤ _ at b
  have apos : 0<Q.area := by rw [Q.area_eq]; exact mul_pos (mul_pos (by norm_num) pi_pos) Q.polar.radiusSq_pos
  have qpos : 0≤Q2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have factor : 0<1-D.Λ*Q.area/(12*π) := by
    apply sub_pos.mpr
    apply (div_lt_one (by positivity : 0<12*π)).mpr
    exact hΛ.trans (by linarith [pi_pos])
  have plus : 0<4*π*Q2+Q.area*(1-D.Λ*Q.area/(12*π)) :=
    add_pos_of_nonneg_of_pos (by positivity) (mul_pos apos factor)
  have ident : (4*π*Q2-Q.area*(1-D.Λ*Q.area/(4*π)))*(4*π*Q2+Q.area*(1-D.Λ*Q.area/(12*π))) =
      (4*π*Q2)^2-(Q.area^2*(1-D.Λ*Q.area/(4*π))*(1-D.Λ*Q.area/(12*π))-(2/3:ℝ)*D.Λ*Q.area^2*Q2) := by
    field_simp [pi_ne_zero]; ring
  change 4*π*Q2 ≤ Q.area*(1-D.Λ*Q.area/(4*π))
  apply le_of_not_gt
  intro bad
  have impossible := mul_pos (sub_pos.mpr bad) plus
  rw [ident] at impossible
  linarith [sq_nonneg (8*π*Q.spin)]

end KerrNewmanAdSMOTS.SphereOrbits
