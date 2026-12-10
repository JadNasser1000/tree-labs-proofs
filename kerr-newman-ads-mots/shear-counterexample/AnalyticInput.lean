import SolvePDE
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section
namespace Treelabs.Cauchy
open Nagumo CollarProgram Metric Filter
open scoped Topology
set_option maxHeartbeats 1600000
abbrev Cylinder := ℂ × Point
abbrev JointField := Cylinder → ℂ

def normalD : Nat → JointField → JointField
  | 0,F => F
  | n+1,F => fun p => fderiv ℂ (normalD n F) p ((1:ℂ),(0:Point))

theorem normalD_analytic (n : Nat) (F : JointField) (p : Cylinder) (h : AnalyticAt ℂ F p) :
    AnalyticAt ℂ (normalD n F) p := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact ((ContinuousLinearMap.apply ℂ ℂ ((1:ℂ),(0:Point))).analyticAt _).comp ih.fderiv

theorem normalD_fiber (n : Nat) (F : JointField) (p : Cylinder) (h : AnalyticAt ℂ F p) :
    normalD n F p = iteratedDeriv n (fun s => F (s,p.2)) p.1 := by
  induction n generalizing p with
  | zero => simp [normalD]
  | succ n ih =>
    have hl : HasDerivAt (fun s : ℂ => (s,p.2)) ((1:ℂ),0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have hd := (normalD_analytic n F p h).differentiableAt.hasFDerivAt.comp_hasDerivAt p.1 hl
    have ha : ∀ᶠ s : ℂ in 𝓝 p.1, AnalyticAt ℂ F (s,p.2) :=
      hl.continuousAt.tendsto.eventually h.eventually_analyticAt
    have he : (fun s => normalD n F (s,p.2)) =ᶠ[𝓝 p.1] iteratedDeriv n (fun s => F (s,p.2)) :=
      ha.mono fun s hs => ih (s,p.2) hs
    rw [iteratedDeriv_succ,← he.deriv_eq]
    exact hd.deriv.symm

def profileCoeff (F : JointField) (n : Nat) (z : Point) :=
  normalD n F (0,z) / (n.factorial:ℂ)

/-- Uniform input-coefficient bounds follow from holomorphy and a bound
on the prescribed profile on a closed cylinder; the order is arbitrary. -/
theorem analytic_profile_bounds (F : JointField) (R ρ K : ℝ) (hρ : 0 < ρ)
    (hF : ∀ s z, ‖s‖ ≤ ρ → ‖z‖ < R → AnalyticAt ℂ F (s,z) ∧ ‖F (s,z)‖ ≤ K)
    (n : Nat) : Hol R (profileCoeff F n) ∧ Bound R 0 (K*(1/ρ)^n) (profileCoeff F n) := by
  constructor
  · intro z hz
    have han := (hF 0 z (by simpa using hρ.le) (by simpa using hz)).1
    have hpair : AnalyticAt ℂ (fun y : Point => ((0:ℂ),y)) z := analyticAt_const.prod analyticAt_id
    exact ((normalD_analytic n F (0,z) han).comp hpair).div analyticAt_const (by exact_mod_cast Nat.factorial_ne_zero n)
  · intro z hz
    have hslice (s : ℂ) (hs : ‖s‖ ≤ ρ) :
        AnalyticAt ℂ (fun w => F (w,z)) s :=
      (hF s z hs hz).1.comp (f := fun w : ℂ => (w,z)) (analyticAt_id.prod analyticAt_const)
    have hd : DifferentiableOn ℂ (fun w => F (w,z)) (closedBall 0 ρ) :=
      fun s hs => (hslice s (by simpa using hs)).differentiableAt.differentiableWithinAt
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ
      (hd.diffContOnCl_ball (by rfl)) (fun s hs => (hF s z (by simpa using (Metric.mem_sphere.mp hs).le) hz).2)
    simp only [pow_zero,mul_one,profileCoeff,norm_div,Complex.norm_natCast]
    rw [normalD_fiber n F (0,z) (hF _ _ (by simpa using hρ.le) hz).1]
    apply (div_le_iff₀ (by positivity)).2
    calc
      _ ≤ _ := hc
      _ = _ := by rw [div_pow,one_pow]; ring

/-- Joint holomorphy at the chart origin gives the bounded cylinder needed
by the recurrence after shrinking once. -/
theorem analytic_profile_cylinder (F : JointField) (h : AnalyticAt ℂ F 0) :
    ∃ r > 0, ∃ K ≥ 0, ∀ s z, ‖s‖ ≤ r → ‖z‖ ≤ r →
      AnalyticAt ℂ F (s,z) ∧ ‖F (s,z)‖ ≤ K := by
  have ha := h.eventually_analyticAt
  have hb : ∀ᶠ p in 𝓝 (0:Cylinder), ‖F p‖ < ‖F 0‖+1 :=
    h.continuousAt.norm.eventually_lt_const (by linarith)
  obtain ⟨r,hr,hm⟩ := Metric.mem_nhds_iff.mp (ha.and hb)
  refine ⟨r/2,by positivity,‖F 0‖+1,by positivity,?_⟩
  intro s z hs hz
  have hmem : (s,z) ∈ ball (0:Cylinder) r := by
    simpa [Prod.norm_def] using (show max ‖s‖ ‖z‖ < r from max_lt (by linarith) (by linarith))
  exact ⟨(hm hmem).1,(hm hmem).2.le⟩

end Treelabs.Cauchy
