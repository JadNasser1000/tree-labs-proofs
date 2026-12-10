module
public import KerrNewmanAdSMOTS.SphereStabilizer

/-! Smooth regular-height sections and smooth descent of invariant observables
from the smooth metric and time action in the original charts. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.SphereOrbits.SmoothAction
open Set Filter Function Topology ActionMetric AreaAction AxialSphere RotationAtlas SpherePotential
open PoleTensors (Plane ex ey)
open scoped ContDiff Topology
variable (A : SmoothAction)

def SmoothMetric := ContDiff ℝ ∞ A.plus.q ∧ ContDiff ℝ ∞ A.minus.q

private theorem density_smooth (D : ActionMetric.Disk) (c : ContDiff ℝ ∞ D.q) :
    ContDiff ℝ ∞ (fun x => ActionMetric.density (D.q x)) := by
  have entry (u v : Plane) : ContDiff ℝ ∞ (fun x => D.q x u v) :=
    (c.clm_apply contDiff_const).clm_apply contDiff_const
  exact (((entry ex ex).mul (entry ey ey)).sub ((entry ex ey).mul (entry ey ex))).sqrt
    (fun x => (D.determinant_pos x).ne')

private theorem smooth_velocity (a : ℝ) (ha : a^2=1) :
    ContDiff ℝ ∞ (fun p => jac (localAction A.act a ha) (0,p) tick) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  have inside : A.act 0 (embed a ha p)∈domain a := by
    obtain ⟨e,_,he⟩ := chart a ha
    rw [A.identity,← he]; exact (e.symm p).property
  have r := (A.local_smooth a ha (0,p) inside).fderiv_right (m:=∞) (by simp)
  exact (r.comp p (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const

theorem potential_smooth {H : Sphere → ℝ} (h : A.Potential H) (m : A.SmoothMetric) :
    ContDiff ℝ ∞ (H ∘ north) ∧ ContDiff ℝ ∞ (H ∘ south) := by
  have northReg : ContDiff ℝ ∞ A.areaAction.plus.form :=
    (density_smooth _ m.1).smul (wedge.contDiff.comp (A.smooth_velocity 1 (by norm_num)))
  have southReg : ContDiff ℝ ∞ A.areaAction.minus.form :=
    (density_smooth _ m.2).smul (wedge.contDiff.comp (A.smooth_velocity (-1) (by norm_num)))
  have go (f : Plane → ℝ) (w : Plane → Covector) (d : ∀ p, HasFDerivAt f (w p) p) (r : ContDiff ℝ ∞ w) :
      ContDiff ℝ ∞ f := contDiff_infty_iff_fderiv.mpr ⟨fun p => (d p).differentiableAt,
        (show fderiv ℝ f=w from funext (fun p => (d p).fderiv)).symm ▸ r⟩
  exact ⟨go _ _ h.2.1 northReg,go _ _ h.2.2.1 southReg.neg⟩

private theorem transverse {F : Plane → ℝ} (reg : ContDiff ℝ ∞ F) (p : Plane)
    (d : fderiv ℝ F p≠0) : ∃ g : ℝ → Plane, ContDiffAt ℝ ∞ g (F p) ∧ g (F p)=p ∧
      (F ∘ g) =ᶠ[𝓝 (F p)] id := by
  obtain ⟨v,hv⟩ : ∃ v, fderiv ℝ F p v≠0 := by
    by_contra! all; exact d (ContinuousLinearMap.ext (fun x => all x))
  let line (s : ℝ) := p+s • v
  have lc : ContDiff ℝ ∞ line := contDiff_const.add (contDiff_id.smul contDiff_const)
  have zero : line 0=p := by simp [line]
  have ld : HasDerivAt line v 0 := ((hasDerivAt_const (0:ℝ) p).add ((hasDerivAt_id (0:ℝ)).smul_const v)).congr_deriv (by simp)
  have dc := ((reg.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq 0 ld zero.symm).hasFDerivAt_equiv hv
  have s := ((reg.comp lc).contDiffAt (x:=0))
  let c := s.toOpenPartialHomeomorph (F ∘ line) dc (by simp)
  have center : (0:ℝ)∈c.source := s.mem_toOpenPartialHomeomorph_source dc (by simp)
  have eq : c 0=F p := by change F (line 0)=_; rw [zero]
  have smooth : ContDiffAt ℝ ∞ c.symm (F p) := eq ▸ s.to_localInverse dc (by simp)
  exact ⟨line ∘ c.symm,lc.contDiffAt.comp _ smooth,by rw [← eq]; exact (congrArg line (c.left_inv center)).trans zero,
    (eq ▸ c.eventually_right_inverse' center)⟩

/-- Through each individual regular point there is a smooth local section of
the height map taking values in one of the two original stereographic charts. -/
theorem regular_section {H : Sphere → ℝ} (h : A.Potential H) (m : A.SmoothMetric) {x : Sphere}
    (hx : x∈A.flow.moving) : ∃ e ∈ ({north,south} : Set (Plane → Sphere)), ∃ g : ℝ → Plane,
      ContDiffAt ℝ ∞ g (H x) ∧ e (g (H x))=x ∧ (H ∘ e ∘ g) =ᶠ[𝓝 (H x)] id := by
  obtain ⟨s,hs⟩ := hx
  have reg := A.potential_smooth h m
  rcases covers x with n|so
  · let p := coords 1 x
    have rep : north p=x := right_inv 1 (by norm_num) x n
    have nz : fderiv ℝ (H ∘ north) p≠0 := by
      rw [(h.2.1 p).fderiv]; intro zero
      have k := (A.areaAction.plus.form_zero_iff p).mp zero
      exact hs (rep ▸ A.areaAction.fixed north _ p A.areaAction.plusGerm A.areaAction.plusDiff k s)
    obtain ⟨g,c,pt,sec⟩ := transverse reg.1 p nz
    rw [← rep]; exact ⟨north,Or.inl rfl,g,c,congrArg north pt,sec⟩
  · let p := coords (-1) x
    have rep : south p=x := right_inv (-1) (by norm_num) x so
    have nz : fderiv ℝ (H ∘ south) p≠0 := by
      rw [(h.2.2.1 p).fderiv]; intro zero
      have k := (A.areaAction.minus.form_zero_iff p).mp (neg_eq_zero.mp (show -A.areaAction.minus.form p=0 from zero))
      exact hs (rep ▸ A.areaAction.fixed south _ p A.areaAction.minusGerm A.areaAction.minusDiff k s)
    obtain ⟨g,c,pt,sec⟩ := transverse reg.2 p nz
    rw [← rep]; exact ⟨south,Or.inr rfl,g,c,congrArg south pt,sec⟩

/-- Physical invariant scalar fields have smooth representatives throughout
the open interval of regular heights, with a continuous representative on the
entire height range. This applies to vector-valued observables as well. -/
theorem regular_observable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Sphere → ℝ} (h : A.Potential H) (m : A.SmoothMetric) (active : ∃ t x, A.act t x≠x)
    (v : Sphere → E) (cv : Continuous v) (inv : ∀ t x, v (A.act t x)=v x)
    (reg : ContDiff ℝ ∞ (v ∘ north) ∧ ContDiff ℝ ∞ (v ∘ south)) :
    ∃ W : ℝ → E, ContinuousOn W (range H) ∧ ContDiffOn ℝ ∞ W (H '' A.flow.moving) ∧ ∀ x, W (H x)=v x := by
  classical
  obtain ⟨w,⟨cont,rep⟩,_⟩ := A.native.descend active h v cv inv
  let W (s : ℝ) := if hs : s∈range H then w ⟨s,hs⟩ else 0
  have agree : ∀ x, W (H x)=v x := fun x => by dsimp only [W]; rw [dite_eq_left (mem_range_self x)]; exact rep x
  refine ⟨W,continuousOn_iff_continuous_domRestrict.mpr ?_,?_,agree⟩
  · exact cont.congr (fun s => by change w s=W s; dsimp only [W]; rw [dite_eq_left s.property])
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨e,he,g,c,_,sec⟩ := A.regular_section h m hx
    have smooth : ContDiff ℝ ∞ (v ∘ e) := by rcases he with h|h <;> subst e; exacts [reg.1,reg.2]
    have eq : W =ᶠ[𝓝 (H x)] (v ∘ e) ∘ g := sec.mono (fun y hy => by
      change H (e (g y))=y at hy; exact (congrArg W hy).symm.trans (agree _))
    exact ((smooth.contDiffAt.comp _ c).congr_of_eventuallyEq eq).contDiffWithinAt

end KerrNewmanAdSMOTS.SphereOrbits.SmoothAction
