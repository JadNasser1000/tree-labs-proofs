module
public import KerrNewmanAdSMOTS.ActionLinearization

/-! A smooth periodic diffeomorphism of a connected plane is determined
by its first derivative at a fixed point if that derivative is the identity.
The proof averages its finite cyclic group and uses local injectivity. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.ActionRigidity
open Set Filter Function
open PoleTensors (Plane)
open scoped Topology ContDiff
variable {f : Plane → Plane} {m : ℕ}

private def avg (f : Plane → Plane) (m : ℕ) (x : Plane) :=
  (m:ℝ)⁻¹ • ∑ i ∈ Finset.range m, f^[i] x

private theorem avg_invariant (hm : f^[m]=id) (x : Plane) : avg f m (f x)=avg f m x := by
  unfold avg; congr 1
  have step := Finset.sum_range_sub' (fun i => f^[i] x) m
  have eq : f^[m] x=x := congrFun hm x
  simp only [eq,iterate_zero_apply,sub_self,Finset.sum_sub_distrib] at step
  simpa only [iterate_succ_apply] using (sub_eq_zero.mp step).symm

private theorem avg_derivative (hf : ContDiff ℝ 1 f) (hm : 0<m) {p : Plane}
    (fix : f p=p) (d : fderiv ℝ f p=ContinuousLinearMap.id ℝ Plane) :
    HasFDerivAt (avg f m) (ContinuousLinearMap.id ℝ Plane) p := by
  have hi : HasFDerivAt f (1 : Plane →L[ℝ] Plane) p := by
    change HasFDerivAt f (ContinuousLinearMap.id ℝ Plane) p
    rw [← d]; exact (hf.differentiable (by decide) p).hasFDerivAt
  have each (i : ℕ) : HasFDerivAt f^[i] (1 : Plane →L[ℝ] Plane) p := by simpa only [one_pow] using hi.iterate fix i
  have sum := HasFDerivAt.fun_sum (u:=Finset.range m) (fun i _ => each i)
  have h := sum.const_smul (m:ℝ)⁻¹
  have v : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  unfold avg
  have norm : (m:ℝ)⁻¹ • (∑ _i ∈ Finset.range m, (1 : Plane →L[ℝ] Plane))=1 := by
    rw [Finset.sum_const,Finset.card_range,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ v,one_smul]
  change HasFDerivAt ((m:ℝ)⁻¹ • (fun a => ∑ i ∈ Finset.range m, f^[i] a)) (1 : Plane →L[ℝ] Plane) p
  simpa only [norm] using h

private theorem avg_regular (hf : ContDiff ℝ 1 f) (m : ℕ) : ContDiff ℝ 1 (avg f m) := by
  have powers (i : ℕ) : ContDiff ℝ 1 f^[i] := by
    induction i with
    | zero => exact contDiff_id
    | succ i ih => exact ih.comp hf
  unfold avg; exact (contDiff_const (c:=(m:ℝ)⁻¹)).smul (ContDiff.sum (fun i _ => powers i))

theorem finite_order_identity (hf : ContDiff ℝ 1 f) (hm : 0<m) (order : f^[m]=id)
    {p : Plane} (fix : f p=p) (d : fderiv ℝ f p=ContinuousLinearMap.id ℝ Plane) : f=id := by
  let K := {x : Plane | f x=x ∧ fderiv ℝ f x=ContinuousLinearMap.id ℝ Plane}
  have cl : IsClosed K := (isClosed_eq hf.continuous continuous_id).inter
    (isClosed_eq (hf.continuous_fderiv (by decide)) continuous_const)
  have op : IsOpen K := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨fx,dx⟩ := hx
    have sm := (avg_regular hf m).contDiffAt (x:=x)
    have ad : HasFDerivAt (avg f m) (ContinuousLinearEquiv.refl ℝ Plane : Plane →L[ℝ] Plane) x :=
      avg_derivative hf hm fx dx
    let c := sm.toOpenPartialHomeomorph _ ad (by decide)
    have mem : x∈c.source := sm.mem_toOpenPartialHomeomorph_source ad (by decide)
    have U := c.open_source.mem_nhds mem
    have V := hf.continuous.continuousAt.tendsto.eventually (fx.symm ▸ U)
    have eq : f =ᶠ[𝓝 x] id := by
      filter_upwards [U,V] with y hy hfy
      exact c.injOn hfy hy (avg_invariant order y)
    filter_upwards [eq,eq.eventuallyEq_nhds] with y h e
    exact ⟨h,e.fderiv_eq.trans fderiv_id⟩
  have all : K=univ := (show IsClopen K from ⟨cl,op⟩).eq_univ ⟨p,fix,d⟩
  exact funext (fun y => (show y∈K by rw [all]; trivial).1)

/-- A finite-order area-preserving linear map of a plane with a fixed direction
acts identically on that plane. -/
theorem linear_identity (L : Plane →L[ℝ] Plane) (hm : 0<m) (lm : L^m=1)
    {k : Plane} (hk : k≠0) (tangent : L k=k)
    (area : ∀ u v, AreaAction.wedge (L u) (L v)=AreaAction.wedge u v) : L=1 := by
  let w : Plane := (-k.2,k.1)
  let b : Plane := ∑ i ∈ Finset.range m, (L^i) w
  have bfix : L b=b := by
    unfold b; rw [map_sum]
    have step := Finset.sum_range_sub' (fun i => (L^i) w) m
    simp only [lm,pow_zero,one_apply_eq_self,sub_self,Finset.sum_sub_distrib] at step
    simpa only [pow_succ',mul_apply_eq_comp] using (sub_eq_zero.mp step).symm
  have preserve (v : Plane) : AreaAction.wedge k (L v)=AreaAction.wedge k v := by
    simpa only [tangent] using area k v
  have orbit (i : ℕ) : AreaAction.wedge k ((L^i) w)=AreaAction.wedge k w := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ',mul_apply_eq_comp,preserve,ih]
  have wpos : 0<AreaAction.wedge k w := by
    have kn : k.1≠0 ∨ k.2≠0 := by by_contra! h; exact hk (Prod.ext h.1 h.2)
    rw [AreaAction.wedge_eval]; change 0<k.1*k.1-k.2*(-k.2)
    rcases kn with h|h <;> nlinarith [sq_pos_of_ne_zero h,sq_nonneg k.1,sq_nonneg k.2]
  have bn : AreaAction.wedge k b≠0 := by
    unfold b; rw [map_sum]
    simp only [orbit,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast hm.ne') wpos.ne'
  apply ContinuousLinearMap.ext; intro v
  let d := AreaAction.wedge k b
  have basis : v=(AreaAction.wedge v b/d) • k+(AreaAction.wedge k v/d) • b := by
    have nz : d≠0 := bn
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      AreaAction.wedge_eval] <;> field_simp [nz] <;> unfold d <;> rw [AreaAction.wedge_eval] <;> ring
  change L v=v
  calc
    L v = L ((AreaAction.wedge v b/d) • k+(AreaAction.wedge k v/d) • b) := congrArg L basis
    _ = v := by rw [map_add,map_smul,map_smul,bfix,show L k=k from tangent]; exact basis.symm

/-- An area-preserving, finite-order map fixing a nonzero tangent vector
at a fixed point is globally the identity. -/
theorem finite_order_area (hf : ContDiff ℝ 1 f) (hm : 0<m) (order : f^[m]=id)
    {p k : Plane} (fix : f p=p) (hk : k≠0) (tangent : fderiv ℝ f p k=k)
    (area : ∀ u v, AreaAction.wedge (fderiv ℝ f p u) (fderiv ℝ f p v)=AreaAction.wedge u v) :
    f=id := by
  let L := fderiv ℝ f p
  have lm : L^m=1 := by
    have h := ((hf.differentiable (by decide) p).hasFDerivAt.iterate fix m)
    rw [order] at h; exact h.unique (hasFDerivAt_id p)
  exact finite_order_identity hf hm order fix (linear_identity L hm lm hk tangent area)

end KerrNewmanAdSMOTS.ActionRigidity
