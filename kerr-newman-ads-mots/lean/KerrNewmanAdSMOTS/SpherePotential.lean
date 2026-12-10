module
public import KerrNewmanAdSMOTS.RotationAtlas
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! A closed 1-form on the two-sphere has a global potential. The charts
here are arbitrary stereographic coordinates on the underlying sphere.
No rotation invariance of the form or choice of action poles is required. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.SpherePotential
open Set Filter AxialSphere RotationAtlas
open PoleTensors (Plane)
open scoped Topology ContDiff
abbrev Covector := Plane →L[ℝ] ℝ
def north := embed 1 (by norm_num)
def south := embed (-1) (by norm_num)
abbrev punctured := {p : Plane | p≠0}

structure ClosedForm where
  plus : Plane → Covector
  minus : Plane → Covector
  plusDiff : Differentiable ℝ plus
  minusDiff : Differentiable ℝ minus
  plusClosed : ∀ p v w, fderiv ℝ plus p v w=fderiv ℝ plus p w v
  minusClosed : ∀ p v w, fderiv ℝ minus p v w=fderiv ℝ minus p w v
  transition : ∀ p ∈ punctured, minus p=(plus (SphereAtlas.inversion p)).comp (fderiv ℝ SphereAtlas.inversion p)

private theorem primitive {w : Plane → Covector} (h : Differentiable ℝ w)
    (c : ∀ p v u, fderiv ℝ w p v u=fderiv ℝ w p u v) :
    ∃ f : Plane → ℝ, ∀ p, HasFDerivAt f (w p) p := by
  obtain ⟨f,hf⟩ := (convex_univ (𝕜:=ℝ) (E:=Plane)).exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_univ h.differentiableOn (fun p _ => c p)
  exact ⟨f,fun p => hf p (mem_univ _)⟩

private theorem charts_overlap (w : ClosedForm) {f g : Plane → ℝ}
    (hf : ∀ p, HasFDerivAt f (w.plus p) p) (hg : ∀ p, HasFDerivAt g (w.minus p) p) :
    ∃ c : ℝ, ∀ p ∈ punctured, g p=f (SphereAtlas.inversion p)+c := by
  have op : IsOpen punctured := isOpen_ne
  have rank : 1<Module.rank ℝ Plane := by simp [Plane]; norm_num
  have conn : IsPreconnected punctured := (isConnected_compl_singleton_of_one_lt_rank rank (0:Plane)).isPreconnected
  have comp (p : Plane) (hp : p ∈ punctured) : HasFDerivAt (f ∘ SphereAtlas.inversion) (w.minus p) p := by
    rw [w.transition p hp]
    exact (hf _).comp p ((smooth_transition.differentiableOn (by decide)).differentiableAt (op.mem_nhds hp)).hasFDerivAt
  exact op.exists_eq_add_of_fderiv_eq conn (fun p _ => (hg p).differentiableAt.differentiableWithinAt)
    (fun p h => (comp p h).differentiableAt.differentiableWithinAt)
    (fun p hp => (hg p).fderiv.trans (comp p hp).fderiv.symm)

private theorem inside (a : ℝ) (ha : a^2=1) (p : Plane) : embed a ha p∈domain a := by
  change 0<1+a*(embed a ha p).val.1; rw [denom]
  exact div_pos (by norm_num) (by linarith [q_nonneg p])

private theorem domain_open (a : ℝ) : IsOpen (domain a) :=
  isOpen_lt continuous_const (continuous_const.add (continuous_const.mul (continuous_fst.comp continuous_subtype_val)))

private theorem chart_cont {H : Sphere → ℝ} (a : ℝ) (ha : a^2=1)
    (hc : Continuous (H ∘ embed a ha)) : ContinuousOn H (domain a) := by
  obtain ⟨e,_,ei⟩ := chart a ha
  apply continuousOn_iff_continuous_domRestrict.mpr
  have h := hc.comp e.continuous
  have eq : (H ∘ embed a ha) ∘ e = (domain a).domRestrict H := by
    funext p; change H (embed a ha (e p))=H p.val
    rw [← ei,e.symm_apply_apply]
  rw [← eq]; exact h

theorem global_potential (w : ClosedForm) : ∃ H : Sphere → ℝ, Continuous H ∧
    (∀ p, HasFDerivAt (H ∘ north) (w.plus p) p) ∧
    (∀ p, HasFDerivAt (H ∘ south) (w.minus p) p) := by
  obtain ⟨f,hf⟩ := primitive w.plusDiff w.plusClosed
  obtain ⟨g,hg⟩ := primitive w.minusDiff w.minusClosed
  obtain ⟨c,overlapEq⟩ := charts_overlap w hf hg
  classical
  let H (p : Sphere) := if p∈domain 1 then f (coords 1 p) else g (coords (-1) p)-c
  have hn : H ∘ north=f := by
    funext p; change H (embed 1 _ p)=f p; simp [H,inside,left_inv]
  have hs : H ∘ south=fun p => g p-c := by
    funext p; change H (embed (-1) _ p)=_
    unfold H
    split_ifs with n
    · have nz : p≠0 := by
        rintro rfl; change 0<1+1*((-1)*((1-q 0)/(1+q 0))) at n
        norm_num [q] at n
      have tr := overlap (-1) (by norm_num) nz
      norm_num only [neg_neg] at tr
      rw [tr,overlapEq p nz]; ring
    · rw [left_inv]
  have dN (p : Plane) : HasFDerivAt (H ∘ north) (w.plus p) p := hn ▸ hf p
  have dS (p : Plane) : HasFDerivAt (H ∘ south) (w.minus p) p := by rw [hs]; exact (hg p).sub_const c
  have cN := chart_cont 1 (by norm_num) (continuous_iff_continuousAt.mpr (fun p => (dN p).continuousAt))
  have cS := chart_cont (-1) (by norm_num) (continuous_iff_continuousAt.mpr (fun p => (dS p).continuousAt))
  refine ⟨H,continuous_iff_continuousAt.mpr (fun p => ?_),dN,dS⟩
  rcases covers p with h|h
  · exact cN.continuousAt ((domain_open 1).mem_nhds h)
  · exact cS.continuousAt ((domain_open (-1)).mem_nhds h)

theorem compact_sphere : CompactSpace Sphere := by
  let Φ : Heights × Circle → Sphere := fun z => rotate z.2 (sectionPoint z.1)
  have h : Continuous Φ := by
    apply Continuous.subtype_mk
    exact ((continuous_fst.comp continuous_subtype_val).comp (continuous_section.comp continuous_fst)).prodMk
      ((continuous_subtype_val.comp continuous_snd).mul ((continuous_snd.comp continuous_subtype_val).comp
        (continuous_section.comp continuous_fst)))
  apply Function.Surjective.compactSpace h
  intro p
  obtain ⟨u,hu⟩ := (orbit_iff (sectionPoint (height p)) p).mpr rfl
  exact ⟨(height p,u),hu⟩

/-- The minimum and maximum of the potential provide two distinct zeros
of every nonzero closed 1-form on the sphere. -/
theorem two_zeros (w : ClosedForm) (nonzero : (∃ p, w.plus p≠0) ∨ (∃ p, w.minus p≠0)) :
    ∃ a b : Sphere, a≠b ∧ ∀ p : Plane,
      (north p=a ∨ north p=b → w.plus p=0) ∧ (south p=a ∨ south p=b → w.minus p=0) := by
  let : CompactSpace Sphere := compact_sphere
  obtain ⟨H,c,n,s⟩ := global_potential w
  have nonempty : (univ : Set Sphere).Nonempty := ⟨north 0,mem_univ _⟩
  obtain ⟨a,_,lo⟩ := isCompact_univ.exists_isMinOn nonempty c.continuousOn
  obtain ⟨b,_,hi⟩ := isCompact_univ.exists_isMaxOn nonempty c.continuousOn
  have l (p : Sphere) : H a≤H p := lo (mem_univ p)
  have h (p : Sphere) : H p≤H b := hi (mem_univ p)
  have ne : a≠b := by
    rintro rfl
    have const : ∀ p, H p=H a := fun p => le_antisymm (h p) (l p)
    have zero (e : Plane → Sphere) (v : Plane → Covector) (d : ∀ p, HasFDerivAt (H ∘ e) (v p) p) (p : Plane) :
        v p=0 := by
      have eq : H ∘ e=fun _ => H a := funext (fun y => const (e y))
      rw [← (d p).fderiv,eq]; simp
    rcases nonzero with ⟨p,hp⟩|⟨p,hp⟩
    · exact hp (zero north w.plus n p)
    · exact hp (zero south w.minus s p)
  have crit (e : Plane → Sphere) (v : Plane → Covector) (d : ∀ p, HasFDerivAt (H ∘ e) (v p) p)
      (p : Plane) (hp : e p=a ∨ e p=b) : v p=0 := by
    rw [← (d p).fderiv]
    rcases hp with ha|hb
    · apply IsLocalMin.fderiv_eq_zero; exact Eventually.of_forall (fun z => by change H (e p)≤H (e z); rw [ha]; exact l _)
    · apply IsLocalMax.fderiv_eq_zero; exact Eventually.of_forall (fun z => by change H (e z)≤H (e p); rw [hb]; exact h _)
  exact ⟨a,b,ne,fun p => ⟨crit north w.plus n p,crit south w.minus s p⟩⟩
end KerrNewmanAdSMOTS.SpherePotential
