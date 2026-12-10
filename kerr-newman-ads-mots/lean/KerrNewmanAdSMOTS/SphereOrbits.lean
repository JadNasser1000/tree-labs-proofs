module
public import KerrNewmanAdSMOTS.ActionMetric
public import KerrNewmanAdSMOTS.OrbitSlice

/-! The intrinsic area potential gives local coordinates on the regular orbit
space of the original isometric sphere action, in arbitrary stereographic charts. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.SphereOrbits
open Filter Set Function Topology AxialSphere RotationAtlas SpherePotential AreaAction ActionMetric
open PoleTensors (Plane)
open scoped Topology ContDiff

structure CircleIsometry extends IsometricAction where
  joint : Continuous (fun z : ℝ × Sphere => act z.1 z.2)
  period : ∀ p, Periodic (fun t => act t p) 1

namespace CircleIsometry
variable (A : CircleIsometry)

def flow : PeriodicOrbits.Flow Sphere where
  act := A.act
  identity := A.identity
  add := A.add
  continuous := A.joint
  periodic := A.period

theorem domain_open (a : ℝ) : IsOpen (domain a) := isOpen_lt continuous_const
  (continuous_const.add (continuous_const.mul (continuous_fst.comp continuous_subtype_val)))

theorem open_chart (a : ℝ) (ha : a^2=1) : IsOpenEmbedding (embed a ha) := by
  obtain ⟨c,_,hc⟩ := chart a ha
  have eq : embed a ha=Subtype.val ∘ c.symm := funext (fun p => (hc p).symm)
  rw [eq]
  exact (domain_open a).isOpenEmbedding_subtypeVal.comp c.symm.isOpenEmbedding

private theorem joint_germ (a : ℝ) (ha : a^2=1) (p : Plane) :
    (fun z : Space => embed a ha (localAction A.act a ha z)) =ᶠ[𝓝 (0,p)]
      fun z => A.act z.1 (embed a ha z.2) := by
  have cont := A.joint.comp (continuous_fst.prodMk ((open_chart a ha).continuous.comp continuous_snd))
  have center : A.act 0 (embed a ha p) ∈ domain a := by
    rw [A.identity]
    obtain ⟨c,_,hc⟩ := chart a ha
    rw [← hc p]; exact (c.symm p).property
  exact ((cont.tendsto (0,p)).eventually ((domain_open a).mem_nhds center)).mono
    (fun z hz => right_inv a ha _ hz)

def Potential (H : Sphere → ℝ) : Prop :=
  Continuous H ∧
  (∀ p, HasFDerivAt (H ∘ north) (A.areaAction.contraction.plus p) p) ∧
  (∀ p, HasFDerivAt (H ∘ south) (A.areaAction.contraction.minus p) p) ∧
  ∀ t p, H (A.act t p)=H p

theorem exists_potential : ∃ H, A.Potential H := A.areaAction.invariant_potential

/-- Every regular orbit has a neighbourhood in the quotient identified by
the intrinsic height with an open real interval. -/
theorem local_coordinate {H : Sphere → ℝ} (h : A.Potential H) :
    IsLocalHomeomorph (A.flow.regularFlow.height (H ∘ Subtype.val) (fun t x => h.2.2.2 t x)) := by
  apply A.flow.regular_height H h.1 h.2.2.2
  intro x hx
  rcases covers x with n|s
  · let p := coords 1 x
    have rep : north p=x := right_inv 1 (by norm_num) x n
    have reg : A.areaAction.plus.velocity p≠0 := by
      intro zero
      obtain ⟨t,ht⟩ := hx
      exact ht (rep ▸ A.areaAction.fixed north _ p A.areaAction.plusGerm A.areaAction.plusDiff zero t)
    rw [← rep]
    exact OrbitSlice.regular_patch A.areaAction.plus p A.flow north (open_chart 1 (by norm_num)) H reg
      (sign:=1) one_ne_zero (fun q => by rw [one_smul]; exact h.2.1 q)
      (A.joint_germ 1 (by norm_num) p) h.2.2.2
  · let p := coords (-1) x
    have rep : south p=x := right_inv (-1) (by norm_num) x s
    have reg : A.areaAction.minus.velocity p≠0 := by
      intro zero
      obtain ⟨t,ht⟩ := hx
      exact ht (rep ▸ A.areaAction.fixed south _ p A.areaAction.minusGerm A.areaAction.minusDiff zero t)
    rw [← rep]
    exact OrbitSlice.regular_patch A.areaAction.minus p A.flow south (open_chart (-1) (by norm_num)) H reg
      (sign:=-(1:ℝ)) (by norm_num) (fun q => by
        have eq : (-(1:ℝ)) • A.areaAction.minus.form q=A.areaAction.contraction.minus q := by
          apply ContinuousLinearMap.ext
          intro v
          change (-1:ℝ)*(A.areaAction.minus.form q v)= -(A.areaAction.minus.form q v)
          ring
        rw [eq]; exact h.2.2.1 q)
      (A.joint_germ (-1) (by norm_num) p) h.2.2.2

end CircleIsometry
end KerrNewmanAdSMOTS.SphereOrbits
