module
public import KerrNewmanAdSMOTS.PoleRotation
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! A regular point of the native sphere has precisely the global periods
as its stabilizer. The two preserved first-order quantities are the axial
generator and the differential of the intrinsic height. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.SphereOrbits.SmoothCircle
open Set Filter Function Topology AxialSphere RotationAtlas ActionMetric SpherePotential AreaAction
open PoleTensors (Plane)
open scoped Topology ContDiff
variable (A : SmoothCircle)

private def stabilizer (x : Sphere) : AddSubgroup ℝ where
  carrier := {t | A.act t x=x}
  zero_mem' := A.identity _
  add_mem' := fun {t s} ht hs => by change A.act (t+s) x=x; rw [A.add,hs,ht]
  neg_mem' := fun {t} ht => by
    change A.act (-t) x=x
    conv => lhs; rw [← (show A.act t x=x from ht)]
    rw [← A.add,neg_add_cancel,A.identity]

private theorem rational_time {x : Sphere} (moving : x∈A.flow.moving) {t : ℝ} (fixed : A.act t x=x) :
    ∃ r : ℚ, (r:ℝ)=t := by
  by_contra hyp
  have irr : Irrational (t/1) := by simpa [Irrational] using hyp
  have sub : AddSubgroup.closure {t,1} ≤ A.stabilizer x := by
    rw [AddSubgroup.closure_le,pair_subset_iff]
    exact ⟨fixed,(show A.act 1 x=A.act 0 x by simpa using A.period x 0).trans (A.identity _)⟩
  have dense := (dense_addSubgroupClosure_pair_iff.mpr irr).mono
    (show (AddSubgroup.closure {t,1} : Set ℝ)⊆(A.stabilizer x : Set ℝ) from sub)
  have cl : IsClosed (A.stabilizer x : Set ℝ) :=
    isClosed_eq (A.joint.comp (continuous_id.prodMk continuous_const)) continuous_const
  have all : (A.stabilizer x : Set ℝ)=univ := by rw [← cl.closure_eq,dense.closure_eq]
  obtain ⟨s,hs⟩ := moving
  exact hs (show s∈A.stabilizer x by rw [← SetLike.mem_coe,all]; trivial)

private theorem chart_stabilizer (a : ℝ) (ha : a^2=1) (p : Plane) (r : ℚ) (C : Chart)
    (flow : C.flow=localAction A.act a ha) (reg : C.velocity p≠0)
    (fixed : A.act r (embed a ha p)=embed a ha p)
    (H : Sphere → ℝ) (sign : ℝ) (nz : sign≠0)
    (dH : HasFDerivAt (H ∘ embed a ha) (sign • C.form p) p)
    (inv : ∀ t x, H (A.act t x)=H x) : A.act r=id := by
  let f (q : Plane) := localAction A.act a ha (r,q)
  let L := fderiv ℝ f p
  let k := C.velocity p
  have period : (r.den:ℝ)*(r:ℝ)=r.num := by rw [Rat.cast_def]; field_simp
  have inner : A.act r (embed a ha p)∈domain a := by
    obtain ⟨c,_,hc⟩ := chart a ha
    rw [fixed,← hc p]; exact (c.symm p).property
  have df : HasFDerivAt f L p := ((A.sliceRegular a ha r p inner).differentiableAt (by decide)).hasFDerivAt
  have fp : f p=p := by change coords a (A.act r _)=_; rw [fixed,left_inv]
  have lm : L^r.den=1 := by
    have j := A.powers_jet a ha r p fixed r.den
    have eq : (fun q => localAction A.act a ha (r.den*r,q))=id := by
      funext q; change coords a (A.act _ _)=_; rw [period,A.integer_time,left_inv]; rfl
    change HasFDerivAt (fun q => localAction A.act a ha (r.den*r,q)) (L^r.den) p at j
    rw [eq] at j; exact j.unique (hasFDerivAt_id p)
  have time := ((C.reg p).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0 (Chart.time_derivative p)
  have chain := df.comp_hasDerivAt_of_eq 0 time (C.atZero p).symm
  have eq : f ∘ (fun s : ℝ => C.flow (s,p)) =ᶠ[𝓝 0] fun s : ℝ => C.flow (s,p) := by
    filter_upwards [A.germ a ha p] with s hs
    change coords a (A.act r (embed a ha (C.flow (s,p))))=C.flow (s,p)
    rw [flow,hs,← A.add,add_comm,A.add,fixed]; rfl
  have fk : L k=k := chain.unique (time.congr_of_eventuallyEq eq)
  let w := sign • C.form p
  have dcomp := (show HasFDerivAt (H ∘ embed a ha) w (f p) by rw [fp]; exact dH).comp p df
  have eh : (H ∘ embed a ha) ∘ f =ᶠ[𝓝 p] H ∘ embed a ha := by
    filter_upwards [A.repr_near a ha r p fixed] with q hq
    exact (congrArg H hq).trans (inv _ _)
  have preserved : w.comp L=w := dcomp.unique (dH.congr_of_eventuallyEq eh)
  have wn : w≠0 := smul_ne_zero nz (fun h => reg ((C.form_zero_iff p).mp h))
  obtain ⟨v,hv⟩ : ∃ v, w v≠0 := by
    by_contra! all
    exact wn (ContinuousLinearMap.ext (fun v => all v))
  have det : orientation L=1 := by
    have same : w (L v)=w v := congrArg (fun M : Plane →L[ℝ] ℝ => M v) preserved
    change sign*(C.density p*wedge k (L v))=sign*(C.density p*wedge k v) at same
    have e := mul_left_cancel₀ (C.positive p).ne' (mul_left_cancel₀ nz same)
    have we : wedge k v≠0 := by intro z; apply hv; change sign*(C.density p*wedge k v)=0; rw [z]; ring
    have area := signed_wedge L k v
    rw [fk,e] at area
    exact (mul_right_cancel₀ we (area.symm.trans (one_mul _).symm))
  apply A.finite_jet_rigidity a ha r p r.den_pos period fixed
  exact ActionRigidity.linear_identity L r.den_pos lm reg fk (fun u v => by rw [signed_wedge,det,one_mul])

theorem regular_stabilizer {x : Sphere} (moving : x∈A.flow.moving) {t : ℝ} (fix : A.act t x=x) :
    A.act t=id := by
  obtain ⟨r,rfl⟩ := A.rational_time moving fix
  obtain ⟨H,h⟩ := A.exists_potential
  obtain ⟨s,hs⟩ := moving
  rcases covers x with n|so
  · let p := coords 1 x
    have rep : north p=x := right_inv 1 (by norm_num) x n
    have k : A.areaAction.plus.velocity p≠0 := fun z =>
      hs (rep ▸ A.areaAction.fixed north _ p A.areaAction.plusGerm A.areaAction.plusDiff z s)
    exact A.chart_stabilizer 1 (by norm_num) p r A.areaAction.plus rfl k (rep ▸ fix) H 1 one_ne_zero
      (by rw [one_smul]; exact h.2.1 p) h.2.2.2
  · let p := coords (-1) x
    have rep : south p=x := right_inv (-1) (by norm_num) x so
    have k : A.areaAction.minus.velocity p≠0 := fun z =>
      hs (rep ▸ A.areaAction.fixed south _ p A.areaAction.minusGerm A.areaAction.minusDiff z s)
    exact A.chart_stabilizer (-1) (by norm_num) p r A.areaAction.minus rfl k (rep ▸ fix) H (-1) (by norm_num)
      (by
        have eq : (-(1:ℝ)) • A.areaAction.minus.form p=A.areaAction.contraction.minus p := by
          apply ContinuousLinearMap.ext
          intro v
          change (-1:ℝ)*(A.areaAction.minus.form p v)= -(A.areaAction.minus.form p v)
          ring
        rw [eq]; exact h.2.2.1 p) h.2.2.2

end KerrNewmanAdSMOTS.SphereOrbits.SmoothCircle
