module
public import KerrNewmanAdSMOTS.SpherePotential
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Infinitesimal area preservation in a Cartesian chart implies that
contraction of the area form with the action generator is closed. -/
@[expose] public section
noncomputable section
namespace KerrNewmanAdSMOTS.AreaAction
open Set Filter SpherePotential
open PoleTensors (Plane)
open scoped Topology ContDiff
abbrev Space := ℝ × Plane
def fstL : Plane →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
def sndL : Plane →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
def wedge : Plane →L[ℝ] Covector := fstL.smulRight sndL - sndL.smulRight fstL
theorem wedge_eval (x y : Plane) : wedge x y=x.1*y.2-x.2*y.1 := rfl
def tick : Space := (1,0)
def spatial (u : Plane) : Space := (0,u)
def jac (F : Space → Plane) (z : Space) (v : Space) := fderiv ℝ F z v
def timeLine (p : Plane) (t : ℝ) : Space := (t,p)
def zeroTime : Plane →L[ℝ] Space := (0 : Plane →L[ℝ] ℝ).prod (.id ℝ Plane)

structure Chart where
  flow : Space → Plane
  reg : ∀ p, ContDiffAt ℝ 2 flow (0,p)
  atZero : ∀ p, flow (0,p)=p
  density : Plane → ℝ
  densityReg : Differentiable ℝ density
  positive : ∀ p, 0<density p
  preserves : ∀ p u v : Plane, (fun t : ℝ => density (flow (t,p))*
    wedge (jac flow (t,p) (spatial u)) (jac flow (t,p) (spatial v))) =ᶠ[𝓝 0]
      fun _ => density p*wedge u v

namespace Chart
variable (C : Chart)
def velocity (p : Plane) := jac C.flow (0,p) tick
def form (p : Plane) := C.density p • wedge (C.velocity p)
private theorem jet_deriv (p : Plane) (v : Space) :
    HasFDerivAt (fun z => jac C.flow z v) ((fderiv ℝ (fderiv ℝ C.flow) (0,p)).flip v) (0,p) := by
  have reg := ((C.reg p).fderiv_right (by decide : 1+1 ≤ (2:ℕ∞ω))).differentiableAt (by decide)
  unfold jac
  simpa only [ContinuousLinearMap.comp_zero,zero_add] using reg.hasFDerivAt.clm_apply (hasFDerivAt_const v ((0,p):Space))

theorem initial (p u : Plane) : jac C.flow (0,p) (spatial u)=u := by
  have h := ((C.reg p).differentiableAt (by decide)).hasFDerivAt.comp p zeroTime.hasFDerivAt
  have eq : C.flow ∘ Prod.mk (0:ℝ)=id := funext C.atZero
  rw [eq] at h
  exact (congrArg (fun M : Plane →L[ℝ] Plane => M u) (h.unique (hasFDerivAt_id p)))

private theorem velocity_deriv (p : Plane) : HasFDerivAt C.velocity
    (((fderiv ℝ (fderiv ℝ C.flow) (0,p)).flip tick).comp zeroTime) p :=
  (C.jet_deriv p tick).comp p zeroTime.hasFDerivAt

theorem form_diff : Differentiable ℝ C.form := fun p =>
  (C.densityReg p).smul (wedge.differentiableAt.comp p (C.velocity_deriv p).differentiableAt)

theorem time_derivative (p : Plane) : HasDerivAt (timeLine p) tick 0 :=
  (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) p)

private theorem time_jac (p u : Plane) :
    HasDerivAt (fun t : ℝ => jac C.flow (t,p) (spatial u)) (fderiv ℝ C.velocity p u) 0 := by
  have h := (C.jet_deriv p (spatial u)).comp_hasDerivAt 0 (time_derivative p)
  apply h.congr_deriv
  rw [(C.velocity_deriv p).fderiv]
  exact (C.reg p).isSymmSndFDerivAt (by simp) _ _

private theorem density_rate (p u v : Plane) :
    fderiv ℝ C.density p (C.velocity p)*wedge u v +
      C.density p*(wedge (fderiv ℝ C.velocity p u) v + wedge u (fderiv ℝ C.velocity p v))=0 := by
  have flow := ((C.reg p).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0 (time_derivative p)
  have rho := (C.densityReg (C.flow (0,p))).hasFDerivAt.comp_hasDerivAt 0 flow
  have du := C.time_jac p u
  have dv := C.time_jac p v
  have dt := (wedge.hasFDerivAt.comp_hasDerivAt 0 du).clm_apply dv
  have both := (rho.mul dt).deriv
  have eq := (C.preserves p u v).deriv_eq
  have hz : deriv (fun t : ℝ => C.density (C.flow (t,p))*
    wedge (jac C.flow (t,p) (spatial u)) (jac C.flow (t,p) (spatial v))) 0=0 := eq.trans (deriv_const ..)
  have eq0 := both.symm.trans hz
  simp only [Function.comp_apply,timeLine,C.atZero,C.initial] at eq0
  exact eq0

private theorem covector_identity (L : Covector) (k u v : Plane) :
    L u*wedge k v-L v*wedge k u=L k*wedge u v := by
  have split (x : Plane) : L x=x.1*L (1,0)+x.2*L (0,1) := by
    have eq : x=x.1 • (1,0)+x.2 • (0,1) := by ext <;> simp
    calc
      L x = L (x.1 • (1,0)+x.2 • (0,1)) := congrArg L eq
      _ = _ := by rw [map_add,map_smul,map_smul]; rfl
  rw [split u,split v,split k]; simp only [wedge_eval]; ring

theorem form_closed (p u v : Plane) : fderiv ℝ C.form p u v=fderiv ℝ C.form p v u := by
  have d := ((C.densityReg p).hasFDerivAt.smul
    (wedge.hasFDerivAt.comp p (C.velocity_deriv p))).fderiv
  change fderiv ℝ (C.density • (wedge ∘ C.velocity)) p u v=fderiv ℝ (C.density • (wedge ∘ C.velocity)) p v u
  rw [d]
  simp only [add_apply,smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
    Function.comp_apply,smul_eq_mul,← (C.velocity_deriv p).fderiv]
  have rate := C.density_rate p u v
  have cov := covector_identity (fderiv ℝ C.density p) (C.velocity p) u v
  simp only [wedge_eval] at rate cov ⊢
  linear_combination rate+cov

theorem form_zero_iff (p : Plane) : C.form p=0 ↔ C.velocity p=0 := by
  constructor
  · intro h
    have x := congrArg (fun L : Covector => L (0,1)) h
    have y := congrArg (fun L : Covector => L (1,0)) h
    have pos := (C.positive p).ne'
    simp [form,wedge_eval,pos] at x y
    exact Prod.ext x y
  · intro h; simp [form,h]

end Chart
end KerrNewmanAdSMOTS.AreaAction
