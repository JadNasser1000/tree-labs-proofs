module
public import KerrNewmanAdSMOTS.LeafConnection

/-! Evaluate the expansion with the physical metric, tangent vectors and
covariant derivative of the outgoing field directly on a family of cuts. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.EmbeddedTube
open Real Filter Function TubeDifferential TubeNormal TubeMetric
open scoped Topology ContDiff

def cutTrace (g : V → Form) (Y K : V → V) (p : V) :=
  let u := vec Y 2 p; let w := vec Y 3 p; let G := g (Y p)
  let χ (i : Nat) (v : V) := covariantLower g (Y p) (vec Y i p) (K p) v (vec K i p)
  (G w w*χ 2 u-G u w*(χ 2 w+χ 3 u)+G u u*χ 3 w)/(G u u*G w w-(G u w)^2)

namespace Surface
variable (S : Surface)

private theorem accel_sheet (i : Nat) (h : 1 ≤ i) :
    ∀ᶠ p in 𝓝 (0:V), S.acceleration i 0 (proj 1 p)=vec S.normal i (proj 1 p) := by
  have eq : vec S.tube 0 ∘ proj 1 =ᶠ[𝓝 0] S.normal ∘ proj 1 :=
    (S.tube_vec 0).mono fun _ e => e
  have ts : Tendsto (proj 1) (𝓝 0) (𝓝 0) := by simpa only [map_zero] using (proj 1).continuous.tendsto 0
  have sm : ContDiffAt ℝ 2 (vec S.tube 0) 0 := (S.tube_reg.fderiv_right (by decide : 2+1≤(3:ℕ∞ω))).clm_apply contDiffAt_const
  filter_upwards [eq.eventuallyEq_nhds,ts.eventually (sm.eventually (by decide)),
    ts.eventually (S.normal_info.1.eventually (by decide))] with p loc s k
  have ld := (s.differentiableAt (by decide)).hasFDerivAt.comp p (proj 1).hasFDerivAt
  have rd := (k.differentiableAt (by decide)).hasFDerivAt.comp p (proj 1).hasFDerivAt
  have same := (ld.congr_of_eventuallyEq loc.symm).unique rd
  have v := congrArg (fun L : V →L[ℝ] V => L (axis i)) same
  change fderiv ℝ (vec S.tube 0) _ _=fderiv ℝ S.normal _ _
  simpa only [ContinuousLinearMap.comp_apply,proj_axis h] using v

theorem physical_trace : S.expansion =ᶠ[𝓝 0] fun t => cutTrace S.ambient S.cuts S.normal (ray 1 t) := by
  have ts : Tendsto (ray 1) (𝓝 0) (𝓝 0) := by
    let L := ContinuousLinearMap.toSpanSingleton ℝ (axis 1)
    change Tendsto L _ _; simpa only [map_zero] using L.continuous.tendsto 0
  have same (t : ℝ) : proj 1 (ray 1 t)=ray 1 t := by simp [ray,proj_axis (by decide : 1≤1)]
  filter_upwards [ts.eventually (S.tube_vec 2),ts.eventually (S.tube_vec 3),ts.eventually (S.tube_vec 0),
    ts.eventually (S.accel_sheet 2 (by decide)),ts.eventually (S.accel_sheet 3 (by decide))] with t u w k a b
  let p := ray 1 t
  have y : S.tube p=S.cuts p := by simpa only [p,same] using S.tube_sheet p
  simp only [same,show (0:Nat)≠2 by decide,show (0:Nat)≠3 by decide,ite_false,ite_true] at u w k a b
  change vec S.tube 2 p=vec S.cuts 2 p at u
  change vec S.tube 3 p=vec S.cuts 3 p at w
  change vec S.tube 0 p=S.normal p at k
  change S.acceleration 2 0 p=vec S.normal 2 p at a
  change S.acceleration 3 0 p=vec S.normal 3 p at b
  change (S.component 3 3 p*S.connection 2 0 2 p-S.component 2 3 p*(S.connection 2 0 3 p+S.connection 3 0 2 p)+
    S.component 2 2 p*S.connection 3 0 3 p)/(S.component 2 2 p*S.component 3 3 p-(S.component 2 3 p)^2)=_
  unfold component connection metricDerivative cutTrace covariantLower
  rw [y,u,w,k,a,b]

end Surface
end KerrNewmanAdSMOTS.EmbeddedTube
