module
public import KerrNewmanAdSMOTS.EmbeddedExpansion

/-! The embedded-cut inequality in a supplied global rotation atlas.
The physical hypotheses use the ambient covariant derivative of the
outgoing normal and the Einstein--Maxwell equation in the constructed chart. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.EmbeddedBound
open Set Real Filter TubeMetric TubeBound TubeCurvature SphereHorizon
open scoped Topology

structure Geometry (D : Data) (v : Scalar) (x : ℝ) (S : EmbeddedTube.Surface) : Prop where
  angular : let d := Surface.reduced D; let R := sqrt D.polar.radiusSq
    S.h =ᶠ[𝓝 0] profile d.f x (sqrt (d.f x)/R)
  lapse : let d := Surface.reduced D; let R := sqrt D.polar.radiusSq
    S.b =ᶠ[𝓝 0] profile (Surface.speed D v) x (sqrt (d.f x)/R)
  radial : let d := Surface.reduced D; let a := sqrt (d.f x)/sqrt D.polar.radiusSq
    S.normalRotation 2 ∘ ray 2 =ᶠ[𝓝 0] fun t => a*d.ωx (coord x a t)
  azimuth : let d := Surface.reduced D; let a := sqrt (d.f x)/sqrt D.polar.radiusSq
    S.normalRotation 3 ∘ ray 3 =ᶠ[𝓝 0] fun _ => a*d.w x
  marginal : S.expansion 0=0
  stable : 0≤deriv S.expansion 0

structure Cut (D : Data) (v : Scalar) (x : ℝ) (S : EmbeddedTube.Surface)
    : Prop extends Geometry D v x S where
  fieldEquation : let z := D.polar.heightOfArea x
    ∃ u v' w t, normalEinstein S.metric.d S.metric.e = D.Λ+
      HorizonFrame.stressKL (HorizonFrame.field (D.electric.rep z) (D.magnetic.rep z) u v' w t)+D.matter.rep z

private theorem along (S : EmbeddedTube.Surface) (i : Nat) :
    S.normalRotation i ∘ ray i =ᶠ[𝓝 0] S.metric.rotation i ∘ ray i := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ (TubeDifferential.axis i)
  have h : Tendsto L (𝓝 0) (𝓝 0) := by simpa only [map_zero] using (L.continuous.continuousAt (x:=0)).tendsto
  exact h.eventually (S.rotation_eq i)

theorem physical_bound (D : Data) (v : Scalar) (pos : ∀ p, 0<v.fn p)
    (atlas : ∀ x ∈ Ioo (-1:ℝ) 1, ∃ S : EmbeddedTube.Surface, Cut D v x S)
    (hΛ : D.Λ*D.area<4*π) :
    let Q2 := (D.charge D.electric.rep)^2+(D.charge D.magnetic.rep)^2
    (8*π*D.spin)^2+(4*π*Q2)^2 ≤ D.area^2*(1-D.Λ*D.area/(4*π))*
      (1-D.Λ*D.area/(12*π))-(2/3:ℝ)*D.Λ*D.area^2*Q2 := by
  apply Surface.physical_bound D v pos _ hΛ
  intro x hx
  obtain ⟨S,c⟩ := atlas x hx
  refine ⟨S.metric,⟨c.angular,c.lapse,(along S 2).symm.trans c.radial,
    (along S 3).symm.trans c.azimuth,?_⟩,S.expansion_eq.self_of_nhds.symm.trans c.marginal,
    S.expansion_eq.deriv_eq ▸ c.stable⟩
  obtain ⟨u,v',w,t,he⟩ := c.fieldEquation
  rw [HorizonFrame.maxwell_normal] at he
  let z := D.polar.heightOfArea x
  let R := sqrt D.polar.radiusSq
  change _ = (-(-D.Λ*D.polar.radiusSq)+(R*D.electric.rep z)^2+
    (R*D.magnetic.rep z)^2+D.polar.radiusSq*D.matter.rep z)/R^2
  have hR : R^2=D.polar.radiusSq := sq_sqrt D.polar.radiusSq_pos.le
  rw [he,mul_pow,mul_pow,hR]
  field_simp [D.polar.radiusSq_pos.ne']; ring

/-- The anti-de Sitter case needs no separate area restriction. -/
theorem negative_lambda_bound (D : Data) (hAdS : D.Λ<0) (v : Scalar)
    (pos : ∀ p, 0<v.fn p)
    (atlas : ∀ x ∈ Ioo (-1:ℝ) 1, ∃ S : EmbeddedTube.Surface, Cut D v x S) :
    let Q2 := (D.charge D.electric.rep)^2+(D.charge D.magnetic.rep)^2
    (8*π*D.spin)^2+(4*π*Q2)^2 ≤ D.area^2*(1-D.Λ*D.area/(4*π))*
      (1-D.Λ*D.area/(12*π))-(2/3:ℝ)*D.Λ*D.area^2*Q2 := by
  have areaPos : 0<D.area := by
    rw [D.area_eq]; exact mul_pos (mul_pos (by norm_num) pi_pos) D.polar.radiusSq_pos
  exact physical_bound D v pos atlas ((mul_neg_of_neg_of_pos hAdS areaPos).trans (mul_pos (by norm_num) pi_pos))

end KerrNewmanAdSMOTS.EmbeddedBound
