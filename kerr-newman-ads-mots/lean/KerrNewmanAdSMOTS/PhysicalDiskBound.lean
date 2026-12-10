module
public import KerrNewmanAdSMOTS.EmbeddedPatch

/-! From ordinary physical disk data to the area, spin and charge bound.
The induced diagonal metric, lapse and both normal-connection components in
the operator are derived from the actual embedded parametrization. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.LatitudePatch.EmbeddedDisk
open Real Filter Set Function AxialSphere SphereHorizon SphereAtlas EmbeddedTube AmbientSources TubeBound TubeMetric TubeDifferential
open scoped Topology
variable {D : Data} {x : ℝ} (B : EmbeddedDisk D x) (hx : x∈Ioo (-1:ℝ) 1)
variable (v : Scalar) (positive : ∀ p, 0<v.fn p)

private theorem ray_tends (i : Nat) : Tendsto (ray i) (𝓝 0) (𝓝 0) := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ (axis i)
  change Tendsto L _ _; simpa only [map_zero] using L.continuous.tendsto 0

theorem intrinsic_matching : let S := B.tube hx v positive
    (S.normalRotation 2 ∘ ray 2 =ᶠ[𝓝 0] fun t => radialScale D x*(Surface.reduced D).ωx (coord x (radialScale D x) t)) ∧
    (S.normalRotation 3 ∘ ray 3 =ᶠ[𝓝 0] fun _ => radialScale D x*(Surface.reduced D).w x) := by
  let S := B.tube hx v positive
  let F := (Surface.reduced D).f
  let a := radialScale D x
  have near : ∀ᶠ p : V in 𝓝 0, (affine D x p).1∈Ioo (-1:ℝ) 1 := by
    have c := (affine_derivative D x (0:V)).continuousAt.fst
    have center : (affine D x 0).1=x := by simp [affine,coord]
    exact c.eventually (isOpen_Ioo.mem_nhds (show (affine D x 0).1∈Ioo (-1:ℝ) 1 by rw [center]; exact hx))
  have leaf (i : Nat) (h : 2 ≤ i) (t : ℝ) : proj 2 (ray i t)=ray i t := by simp [ray,proj_axis h]
  constructor
  · filter_upwards [(ray_tends 2).eventually (B.rotation_on_leaf hx v positive 2 (by decide)),
      (ray_tends 2).eventually near] with t conn hz
    rw [leaf 2 (by decide)] at conn
    apply conn.trans
    have eq := (normalized D hx hz).2.2.2.1
    have ht : (affine D x (ray 2 t)).1=coord x a t := by simp [affine,ray,axis,a]
    rw [ht] at eq; exact eq
  · filter_upwards [(ray_tends 3).eventually (B.rotation_on_leaf hx v positive 3 (by decide)),
      (ray_tends 3).eventually near] with t conn hz
    rw [leaf 3 (by decide)] at conn
    apply conn.trans
    have eq := (normalized D hx hz).2.2.2.2
    have ht : (affine D x (ray 3 t)).1=x := by simp [affine,ray,axis,coord]
    rw [ht,(scales D hx).2.2] at eq; exact eq

theorem compatible (marginal : (B.tube hx v positive).expansion 0=0)
    (stable : 0≤deriv (B.tube hx v positive).expansion 0) :
    EmbeddedBound.Geometry D v x (B.tube hx v positive) :=
  ⟨EventuallyEq.rfl,EventuallyEq.rfl,(B.intrinsic_matching hx v positive).1,
    (B.intrinsic_matching hx v positive).2,marginal,stable⟩

/-- The electric, magnetic and matter scalars are physical evaluations at the
original cut. The normal Einstein equation follows from the full tensor equation. -/
theorem negative_lambda_bound (D : Data) (hΛ : D.Λ<0) (v : Scalar) (pos : ∀ p, 0<v.fn p)
    (disks : ∀ x (hx : x∈Ioo (-1:ℝ) 1), ∃ (B : EmbeddedDisk D x) (E : Equations B.ambient D.Λ),
      let S := B.tube hx v pos; let z := D.polar.heightOfArea x
      S.expansion 0=0 ∧ 0≤deriv S.expansion 0 ∧
      D.electric.rep z=E.maxwell (S.X 0) (S.k 0) (S.l 0) ∧
      D.magnetic.rep z=E.maxwell (S.X 0) (vec S.X 2 0) (vec S.X 3 0) ∧
      D.matter.rep z=8*π*E.matter (S.X 0) (S.k 0) (S.l 0)) :
    let Q2 := (D.charge D.electric.rep)^2+(D.charge D.magnetic.rep)^2
    (8*π*D.spin)^2+(4*π*Q2)^2 ≤ D.area^2*(1-D.Λ*D.area/(4*π))*
      (1-D.Λ*D.area/(12*π))-(2/3:ℝ)*D.Λ*D.area^2*Q2 := by
  apply AmbientSources.negative_lambda_bound D hΛ v pos
  intro x hx
  obtain ⟨B,E,zero,stable,e,b,t⟩ := disks x hx
  exact ⟨B.tube hx v pos,E,B.compatible hx v pos zero stable,e,b,t⟩

end KerrNewmanAdSMOTS.LatitudePatch.EmbeddedDisk
