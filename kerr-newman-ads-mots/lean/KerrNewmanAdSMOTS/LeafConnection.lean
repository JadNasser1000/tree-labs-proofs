module
public import KerrNewmanAdSMOTS.EmbeddedExpansion

/-! The normal rotation on the constructed null tube on its original leaf
is the negative ambient covariant derivative of the supplied outgoing normal
contracted with the supplied incoming normal. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.EmbeddedTube
open Real Filter Function TubeDifferential TubeNormal TubeMetric
open scoped Topology ContDiff

def covariantLower (g : V → Form) (z U K L dK : V) : ℝ :=
  g z dK L+((fderiv ℝ g z U) K L+(fderiv ℝ g z K) U L-(fderiv ℝ g z L) U K)/2

namespace Surface
variable (S : Surface)

theorem normal_leaf_derivative (i : Nat) (hi : 2 ≤ i) :
    (fun p => S.acceleration i 0 (proj 2 p)) =ᶠ[𝓝 0] fun p => vec S.k i (proj 2 p) := by
  have eq : vec S.tube 0 ∘ proj 2 =ᶠ[𝓝 0] S.k ∘ proj 2 := S.tube_vec_leaf 0
  have ps : Tendsto (proj 2) (𝓝 0) (𝓝 0) := by simpa only [map_zero] using (proj 2).continuous.tendsto 0
  have sm : ContDiffAt ℝ 2 (vec S.tube 0) 0 := (S.tube_reg.fderiv_right (by decide : 2+1≤(3:ℕ∞ω))).clm_apply contDiffAt_const
  filter_upwards [eq.eventuallyEq_nhds,ps.eventually (sm.eventually (by decide)),
    ps.eventually (S.outgoingReg.eventually (by decide))] with p loc s k
  have ld := (s.differentiableAt (by decide)).hasFDerivAt.comp p (proj 2).hasFDerivAt
  have rd := (k.differentiableAt (by decide)).hasFDerivAt.comp p (proj 2).hasFDerivAt
  have same := (ld.congr_of_eventuallyEq loc.symm).unique rd
  have axisEq := congrArg (fun M : V →L[ℝ] V => M (axis i)) same
  change fderiv ℝ (vec S.tube 0) _ _=fderiv ℝ S.k _ _
  simpa only [ContinuousLinearMap.comp_apply,proj_axis hi] using axisEq

theorem normal_form (i : Nat) (hi : 2 ≤ i) : ∀ᶠ p in 𝓝 (0:V),
    let q := proj 2 p
    S.normalRotation i q= -covariantLower S.ambient (S.X q) (vec S.X i q) (S.k q) (S.l q) (vec S.k i q) := by
  let P := proj 2
  have ts : Tendsto (fun p : V => P p 2) (𝓝 0) (𝓝 0) := by
    have c : Continuous (fun p : V => P p 2) := (continuous_apply (2:Fin 4)).comp P.continuous
    exact c.tendsto 0
  have nz : S.b 0≠0 := by rw [S.lapseUnit]; norm_num
  filter_upwards [S.normal_leaf_derivative i hi,S.tube_vec_leaf i,S.tube_vec_leaf 0,
    S.tube_vec_leaf 1,S.frame,ts.eventually (S.lapseReg.continuousAt.eventually_ne nz)] with p acc vi vk vl frame lapse
  let q := proj 2 p
  have lhs : vec S.tube i q=vec S.X i q := by simpa only [frameVec,show i≠0 by omega,show i≠1 by omega,ite_false] using vi
  have v0 : vec S.tube 0 q=S.k q := vk
  have v1 : vec S.tube 1 q=(-S.b (q 2)) • S.l q := vl
  have bne : S.b (q 2)≠0 := lapse
  have norm : S.ambient (S.X q) (S.k q) (S.l q)= -1 := frame.kl
  have tube : S.tube q=S.X q := S.tube_leaf p
  change (S.ambient (S.tube q) (S.acceleration i 0 q) (vec S.tube 1 q)+
    (S.metricDerivative i 0 1 q+S.metricDerivative 0 i 1 q-S.metricDerivative 1 i 0 q)/2)/
    S.component 0 1 q=_
  unfold metricDerivative component covariantLower
  change S.acceleration i 0 q=vec S.k i q at acc
  rw [tube,acc,lhs,v0,v1]
  simp only [map_smul,smul_apply,smul_eq_mul,norm]
  field_simp [bne]; ring

end Surface
end KerrNewmanAdSMOTS.EmbeddedTube
