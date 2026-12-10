module
public import KerrNewmanAdSMOTS.SphereEndpoints

/-! Linearizing coordinates at a pole of the original sphere action. Project
the ambient orbit through a fixed linear map before averaging. This keeps the
integrand smooth even when an orbit crosses the omitted point of a chart. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.SphereOrbits
open Filter Set Function MeasureTheory Topology ActionMetric RotationAtlas AxialSphere SpherePotential
open PoleTensors (Plane)
open scoped Topology ContDiff

structure SmoothAction extends CircleIsometry where
  ambientRegular : ∀ a ha, ContDiff ℝ ∞
    (fun z : Plane × ℝ => (act z.2 (embed a ha z.1)).val)

private def raw (a : ℝ) (y : ℝ × ℂ) : Plane := (y.2.re/(1+a*y.1),y.2.im/(1+a*y.1))

private theorem raw_smooth (a : ℝ) {y : ℝ × ℂ} (hy : 1+a*y.1≠0) : ContDiffAt ℝ ∞ (raw a) y := by
  have d : ContDiffAt ℝ ∞ (fun z : ℝ × ℂ => 1+a*z.1) y :=
    contDiffAt_const.add (contDiffAt_const.mul contDiffAt_fst)
  exact ((Complex.reCLM.contDiff.comp contDiff_snd).contDiffAt.div d hy).prodMk
    ((Complex.imCLM.contDiff.comp contDiff_snd).contDiffAt.div d hy)

namespace SmoothAction
variable (A : SmoothAction)

def native : SmoothCircle where
  toCircleIsometry := A.toCircleIsometry
  sliceRegular a ha t p inside := by
    have c := ((A.ambientRegular a ha).comp (contDiff_id.prodMk (contDiff_const (c:=t)))).contDiffAt (x:=p)
    exact ((raw_smooth a (y:=(A.act t (embed a ha p)).val) inside.out.ne').comp p c).of_le (by simp : (1:ℕ∞ω)≤∞)

theorem local_smooth (a : ℝ) (ha : a^2=1) (z : AreaAction.Space)
    (inside : A.act z.1 (embed a ha z.2)∈domain a) :
    ContDiffAt ℝ ∞ (localAction A.act a ha) z := by
  have c := ((A.ambientRegular a ha).comp (contDiff_snd.prodMk contDiff_fst)).contDiffAt (x:=z)
  change ContDiffAt ℝ ∞ (raw a ∘ (fun y : AreaAction.Space => (A.act y.1 (embed a ha y.2)).val)) z
  exact (raw_smooth a (y:=(A.act z.1 (embed a ha z.2)).val) inside.out.ne').comp z c

end SmoothAction

/-- A working chart at an actual fixed point in either initial stereographic disk. -/
structure Pole (A : SmoothAction) where
  a : ℝ
  sign : a^2=1
  p : Plane
  fixed : ∀ t, A.act t (embed a sign p)=embed a sign p

namespace Pole
variable {A : SmoothAction} (P : Pole A)

private abbrev e := embed P.a P.sign
private abbrev point := P.e P.p
private abbrev action (t : ℝ) (x : Plane) := localAction A.act P.a P.sign (t,x)
private def project := fderiv ℝ (raw P.a) P.point.val

private def observed (z : Plane × ℝ) : Plane :=
  P.project ((A.act z.2 (P.e z.1)).val-P.point.val)

private theorem observed_smooth : ContDiff ℝ ∞ P.observed :=
  P.project.contDiff.comp ((A.ambientRegular P.a P.sign).sub contDiff_const)

private theorem inside : P.point ∈ domain P.a := by
  obtain ⟨c,_,eq⟩ := chart P.a P.sign
  change embed P.a P.sign P.p∈_; rw [← eq]; exact (c.symm P.p).property

private def projected (t : ℝ) := (fderiv ℝ P.observed (P.p,t)).comp ActionLinearization.PlaneAction.spatial
private theorem projected_slice (t : ℝ) : HasFDerivAt (fun x => P.observed (x,t)) (P.projected t) P.p :=
  (P.observed_smooth.differentiable (by decide) _).hasFDerivAt.comp P.p
    ((hasFDerivAt_id P.p).prodMk (hasFDerivAt_const t P.p))

private theorem projected_native (t : ℝ) : HasFDerivAt (P.action t) (P.projected t) P.p := by
  let f (x : Plane) := (A.act t (P.e x)).val
  have c : ContDiff ℝ ∞ f := (A.ambientRegular P.a P.sign).comp (contDiff_id.prodMk contDiff_const)
  have d := (c.differentiable (by decide) P.p).hasFDerivAt
  have fp : f P.p=P.point.val := congrArg Subtype.val (P.fixed t)
  have raw_d : HasFDerivAt (raw P.a) P.project (f P.p) := by
    rw [fp]; exact ((raw_smooth _ (y:=P.point.val) P.inside.out.ne').differentiableAt (by simp)).hasFDerivAt
  have obs : HasFDerivAt (fun x => P.observed (x,t)) (P.project.comp (fderiv ℝ f P.p)) P.p := by
    exact P.project.hasFDerivAt.comp _ (d.sub_const _)
  rw [← obs.unique (P.projected_slice t)]
  exact raw_d.comp _ d

def tangent (t : ℝ) := fderiv ℝ (fun x => localAction A.act P.a P.sign (t,x)) P.p
private theorem tangent_eq (t : ℝ) : P.tangent t=P.projected t := (P.projected_native t).fderiv
theorem native_derivative (t : ℝ) :
    HasFDerivAt (fun x => localAction A.act P.a P.sign (t,x)) (P.tangent t) P.p := by
  rw [P.tangent_eq]; exact P.projected_native t
private theorem slice (t : ℝ) : HasFDerivAt (fun x => P.observed (x,t)) (P.tangent t) P.p := by
  rw [P.tangent_eq]; exact P.projected_slice t

theorem tangent_zero : P.tangent 0=1 := by
  have h : HasFDerivAt (P.action 0) (P.tangent 0) P.p := P.native_derivative 0
  rw [show P.action 0=id from funext (A.initial P.a P.sign)] at h
  exact h.unique (hasFDerivAt_id _)

private theorem compose_observed (x : Plane) (t s : ℝ) (hx : A.act s (P.e x)∈domain P.a) :
    P.observed (P.action s x,t)=P.observed (x,t+s) := by
  unfold observed
  change P.project ((A.act t (embed P.a P.sign (coords P.a (A.act s (P.e x))))).val-_)=_
  rw [right_inv _ _ _ hx,← A.add]

theorem tangent_add (t s : ℝ) : P.tangent (t+s)=(P.tangent t).comp (P.tangent s) := by
  have fp : P.action s P.p=P.p := by change coords _ (A.act s _)=_; rw [P.fixed,left_inv]
  have outer : HasFDerivAt (fun x => P.observed (x,t)) (P.tangent t) (P.action s P.p) := fp.symm ▸ P.slice t
  have d := outer.comp P.p (P.native_derivative s)
  have cont := A.joint.comp ((continuous_const (y:=s)).prodMk (CircleIsometry.open_chart P.a P.sign).continuous)
  have eq : (fun x => P.observed (x,t+s)) =ᶠ[𝓝 P.p] (fun x => P.observed (x,t)) ∘ P.action s := by
    have inside : A.act s P.point∈domain P.a := by rw [P.fixed]; exact P.inside
    exact ((cont.tendsto P.p).eventually ((CircleIsometry.domain_open P.a).mem_nhds inside)).mono
      (fun q hq => (P.compose_observed q t s hq).symm)
  exact (P.slice _).unique (d.congr_of_eventuallyEq eq)

theorem tangent_periodic : Periodic P.tangent 1 := by
  intro t
  have eq : (fun x => P.observed (x,t+1))=fun x => P.observed (x,t) := by
    funext x; unfold observed; rw [show A.act (t+1) (P.e x)=A.act t (P.e x) from A.period _ _]
  have h := P.slice (t+1)
  rw [eq] at h; exact h.unique (P.slice _)

theorem tangent_smooth : ContDiff ℝ ∞ P.tangent := by
  rw [show P.tangent=P.projected from funext P.tangent_eq]
  exact ((P.observed_smooth.fderiv_right (m:=∞) (by simp)).comp
    (contDiff_const.prodMk (contDiff_id (E:=ℝ)))).clm_comp contDiff_const

private def integrand (z : Plane × ℝ) := P.tangent (-z.2) (P.observed z)
private def average (x : Plane) := ∫ t in (0:ℝ)..1, P.integrand (x,t)
private theorem integrand_smooth : ContDiff ℝ ∞ P.integrand :=
  (P.tangent_smooth.comp contDiff_snd.neg).clm_apply P.observed_smooth

private theorem average_smooth : ContDiff ℝ ∞ P.average := by
  have h := ContDiff.parametric_integral (μ:=volume) (n:=⊤) (f:=fun x t => P.integrand (x,t))
    (isCompact_Icc (a:=(0:ℝ)) (b:=1)) Ioc_subset_Icc_self (by simp) P.integrand_smooth
  unfold average; simpa only [intervalIntegral.integral_of_le zero_le_one] using h

private theorem average_derivative : HasFDerivAt P.average (ContinuousLinearMap.id ℝ Plane) P.p := by
  have jet (t : ℝ) : fderiv ℝ (fun x => P.integrand (x,t)) P.p=ContinuousLinearMap.id ℝ Plane := by
    change fderiv ℝ ((P.tangent (-t)) ∘ (fun x => P.observed (x,t))) P.p=_
    rw [((P.tangent (-t)).hasFDerivAt.comp P.p (P.slice t)).fderiv,← P.tangent_add,neg_add_cancel,P.tangent_zero]; rfl
  have h := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ:=volume) (a:=0) (b:=1)
    (f:=fun x t => P.integrand (x,t)) (univ_mem : (univ : Set Plane)∈𝓝 P.p)
    ((P.integrand_smooth.of_le (by simp : (1:ℕ∞ω)≤∞)).contDiffOn)
  unfold average; simpa only [jet,intervalIntegral.integral_const,sub_zero,one_smul] using h

private theorem average_equivariant (s : ℝ) (x : Plane) (hx : A.act s (P.e x)∈domain P.a) :
    P.average (P.action s x)=P.tangent s (P.average x) := by
  let g (t : ℝ) := P.integrand (x,t)
  have per : Periodic g 1 := by
    intro t
    change P.tangent (-(t+1)) (P.observed (x,t+1))=P.tangent (-t) (P.observed (x,t))
    rw [show -(t+1)= -t-1 by ring,P.tangent_periodic.sub_eq]
    unfold observed; rw [show A.act (t+1) (P.e x)=A.act t (P.e x) from A.period _ _]
  have eq (t : ℝ) : P.integrand (P.action s x,t)=P.tangent s (g (t+s)) := by
    unfold g integrand
    rw [P.compose_observed x t s hx,← ContinuousLinearMap.comp_apply,← P.tangent_add,
      show s+ -(t+s)= -t by ring]
  have c : Continuous g := P.integrand_smooth.continuous.comp ((continuous_const (y:=x)).prodMk continuous_id)
  have same : (∫ t in (0:ℝ)..1, g (t+s))=∫ t in (0:ℝ)..1, g t := by
    rw [intervalIntegral.integral_comp_add_right]; simpa only [zero_add,add_comm 1 s] using per.intervalIntegral_add_eq s 0
  unfold average
  simp_rw [eq]
  have shifted : Continuous (fun t => g (t+s)) := c.comp (continuous_id.add continuous_const)
  rw [(P.tangent s).intervalIntegral_comp_comm (shifted.intervalIntegrable (μ:=volume) 0 1),same]

/-- A smooth coordinate on the native sphere near the pole intertwines all
times with the derivative representation. Its inverse is smooth at the pole. -/
theorem local_chart : ∃ c : OpenPartialHomeomorph Plane Plane, P.p∈c.source ∧ c P.p=0 ∧
    ContDiff ℝ ∞ c ∧ ContDiffAt ℝ ∞ c.symm 0 ∧ ∀ t x, A.act t (embed P.a P.sign x)∈domain P.a →
      c (localAction A.act P.a P.sign (t,x))=P.tangent t (c x) := by
  have zero : P.average P.p=0 := by simp [average,integrand,observed,P.fixed]
  have d : HasFDerivAt P.average (ContinuousLinearEquiv.refl ℝ Plane : Plane →L[ℝ] Plane) P.p := P.average_derivative
  have sm := P.average_smooth.contDiffAt (x:=P.p)
  have inv := sm.to_localInverse d (by simp)
  rw [zero] at inv
  exact ⟨sm.toOpenPartialHomeomorph _ d (by simp),sm.mem_toOpenPartialHomeomorph_source d (by simp),
    zero,P.average_smooth,inv,P.average_equivariant⟩

/-- An ambient linear observation has a nonsingular averaged first derivative
at the pole, even though its individual orbit samples are in ambient coordinates. -/
theorem ambient_seed : ∃ L : (ℝ × ℂ) →L[ℝ] Plane,
    HasFDerivAt (fun q => ∫ t in (0:ℝ)..1,
      P.tangent (-t) (L ((A.act t (embed P.a P.sign q)).val-(embed P.a P.sign P.p).val)))
      (ContinuousLinearMap.id ℝ Plane) P.p := ⟨P.project,P.average_derivative⟩

end Pole
end KerrNewmanAdSMOTS.SphereOrbits
