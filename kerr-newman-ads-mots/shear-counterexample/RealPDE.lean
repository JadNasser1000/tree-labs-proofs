import Gradient
import Gauge

noncomputable section
namespace Treelabs.SeedCharts
open Metric Filter Treelabs.Cauchy Treelabs.CollarProgram Treelabs.Nagumo
open scoped Topology
set_option maxHeartbeats 1800000
abbrev RealPoint := I → ℝ
def physical (f : Field) (x : RealPoint) := (f (embed x)).re
def realDx (a : I) (f : RealPoint → ℝ) (x : RealPoint) := fderiv ℝ f x (Pi.single a 1)
def inclusion : RealPoint →L[ℝ] Point :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

theorem physical_angular_derivative (a : I) (f : Field) (x : RealPoint)
    (h : DifferentiableAt ℂ f (embed x)) :
    realDx a (physical f) x = (D a f (embed x)).re := by
  have hF := Complex.reCLM.hasFDerivAt.comp x
    ((h.hasFDerivAt.restrictScalars ℝ).comp x inclusion.hasFDerivAt)
  have e : inclusion (Pi.single a 1) = axis a := by
    funext i
    by_cases hi : i=a
    · subst i; simp [inclusion,axis]
    · simp [inclusion,axis,Pi.single_eq_of_ne hi]
  change fderiv ℝ ((Complex.reCLM : ℂ → ℝ) ∘ f ∘ embed) x _ = _
  rw [hF.fderiv]
  change ((fderiv ℂ f (embed x)) (inclusion (Pi.single a 1))).re = _
  rw [e]; rfl

def realLookup (u : Slot → RealPoint → ℝ) (t : ℝ) : Expr → RealPoint → ℝ
  | .known f => fun x => (f (t,embed x)).re
  | .var i => u i
  | .neg p => -realLookup u t p
  | .add p q => realLookup u t p + realLookup u t q
  | .mul p q => realLookup u t p * realLookup u t q
  | .dx a p => realDx a (realLookup u t p)

private theorem lookup_reflects (u : Slot → Field) (hu : ∀ i, Reflects (u i)) (t : ℝ)
    (P : Expr) (hf : ∀ f ∈ leaves P, Reflects f) : Reflects (lookup id u t P) := by
  classical
  induction P with
  | known f =>
    intro z
    exact (congrArg f (show ((t:ℂ),star z) = star ((t:ℂ),z) from Prod.ext (by simp) rfl)).trans
      (hf _ (Finset.mem_singleton_self _) _)
  | var i => exact hu i
  | neg p ih => intro z; exact (congrArg Neg.neg (ih hf z)).trans (star_neg _).symm
  | add p q ip iq =>
    intro z
    exact (congrArg₂ (·+·) (ip (fun f h => hf f (Finset.mem_union_left _ h)) z)
      (iq (fun f h => hf f (Finset.mem_union_right _ h)) z)).trans (star_add ..).symm
  | mul p q ip iq =>
    intro z
    exact (congrArg₂ (·*·) (ip (fun f h => hf f (Finset.mem_union_left _ h)) z)
      (iq (fun f h => hf f (Finset.mem_union_right _ h)) z)).trans (star_mul' ..).symm
  | dx a p ih => exact reflects_angular a (ih hf)

private theorem diff_order_zero (u : Slot → Field) (t : ℂ) (P : Expr) (z : Point)
    (hu : ∀ i, DifferentiableAt ℂ (u i) z)
    (hf : ∀ f ∈ leaves P, DifferentiableAt ℂ (fun w => f (t,w)) z) (hn : order P = 0) :
    DifferentiableAt ℂ (lookup id u t P) z := by
  classical
  induction P with
  | known f => exact hf _ (Finset.mem_singleton_self _)
  | var i => exact hu i
  | neg p ih => exact (ih hf hn).neg
  | add p q ip iq =>
    change max (order p) (order q) = 0 at hn
    exact (ip (fun f h => hf _ (Finset.mem_union_left _ h)) (by omega)).add
      (iq (fun f h => hf _ (Finset.mem_union_right _ h)) (by omega))
  | mul p q ip iq =>
    change order p + order q = 0 at hn
    exact (ip (fun f h => hf _ (Finset.mem_union_left _ h)) (by omega)).mul
      (iq (fun f h => hf _ (Finset.mem_union_right _ h)) (by omega))
  | dx a p ip => simp [order] at hn

/-- Complexification commutes with evaluating the full first-order program
on the real slice, including real Fréchet derivatives of angular fields. -/
theorem restrict_program (u : Slot → Field) (t : ℝ) (P : Expr) (r : ℝ)
    (hu : ∀ i, Reflects (u i)) (hf : ∀ f ∈ leaves P, Reflects f)
    (hU : ∀ i x, ‖embed x‖ < r → DifferentiableAt ℂ (u i) (embed x))
    (hF : ∀ f ∈ leaves P, ∀ x, ‖embed x‖ < r →
      DifferentiableAt ℂ (fun w => f (t,w)) (embed x)) (ho : order P ≤ 1) :
    ∀ x, ‖embed x‖ < r → realLookup (fun i => physical (u i)) t P x =
      physical (lookup id u t P) x := by
  classical
  induction P with
  | known | var => intros; rfl
  | neg p ih => intro x hx; exact (congrArg Neg.neg (ih hf hF ho x hx)).trans (by rfl)
  | add p q ip iq =>
    intro x hx
    change max (order p) (order q) ≤ 1 at ho
    exact congrArg₂ (·+·)
      (ip (fun f h => hf _ (Finset.mem_union_left _ h)) (fun f h => hF _ (Finset.mem_union_left _ h)) (by omega) x hx)
      (iq (fun f h => hf _ (Finset.mem_union_right _ h)) (fun f h => hF _ (Finset.mem_union_right _ h)) (by omega) x hx)
  | mul p q ip iq =>
    intro x hx
    change order p + order q ≤ 1 at ho
    have hfp := fun f h => hf f (Finset.mem_union_left (leaves q) h)
    have e := lookup_reflects u hu t p hfp (embed x)
    rw [embed_fixed] at e
    have him := Complex.conj_eq_iff_im.mp e.symm
    have ep := ip hfp (fun f h => hF _ (Finset.mem_union_left _ h)) (by omega) x hx
    have eqn := iq (fun f h => hf _ (Finset.mem_union_right _ h)) (fun f h => hF _ (Finset.mem_union_right _ h)) (by omega) x hx
    exact (congrArg₂ (·*·) ep eqn).trans (by simp [physical,lookup,Complex.mul_re,him])
  | dx a p ih =>
    intro x hx
    change order p+1 ≤ 1 at ho
    have hop : order p = 0 := by omega
    have hopen : IsOpen {v : RealPoint | ‖embed v‖ < r} :=
      isOpen_lt (inclusion.continuous.norm) continuous_const
    have he : realLookup (fun i => physical (u i)) t p =ᶠ[𝓝 x] physical (lookup id u t p) := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact ih hf hF (by omega) y hy
    change fderiv ℝ _ x _ = _
    rw [he.fderiv_eq]
    exact physical_angular_derivative a _ x (diff_order_zero u t p _ (fun i => hU i x hx)
      (fun f h => hF f h x hx) hop)

/-- Real, two-sided solution of the first-order collar equations for the
actual seed, including propagation of the angular-gradient constraint. All
derivatives of unknowns appearing on the right are taken over ℝ. -/
theorem physical_seed_collar (north : Bool) (y : RealPoint) :
    ∃ r > 0, ∃ ε > 0, ∃ u : ℝ → Slot → RealPoint → ℝ,
      (∀ i x, ‖embed x‖ < r → u 0 i x = physical (seedCorner north y i) x) ∧
      ∀ t, |t| < ε → ∀ x, ‖embed x‖ < r →
        (∀ i, HasDerivAt (fun s => u s i x)
          (realLookup (u t) t (rhs (prescribed north y) i) x) t) ∧
        ∀ a, u t (.p a) x = realDx a (u t .u) x := by
  let d := prescribed north y
  let ini := seedCorner north y
  let U := canonical d ini
  obtain ⟨r,hr,ε,hε,hi,_,hd⟩ := real_seed_chart_collar north y
  obtain ⟨r',hr',ε',hε',hGrad⟩ := seed_gradient north y
  obtain ⟨hb,hinit⟩ := prescribed_data_analytic north y
  obtain ⟨R,hR,K,_,_,_,_,hF⟩ := input_cylinder d id ini hinit (prescribed_rhs_analytic _ hb)
  obtain ⟨hbg,hfr⟩ := real_seed_inputs north y
  refine ⟨min r (min r' R),lt_min hr (lt_min hr' hR),min ε (min ε' R),
    lt_min hε (lt_min hε' hR),fun t i => physical (U t i),?_,?_⟩
  · intro i x hx; exact congrArg Complex.re (hi i x (lt_min_iff.mp hx).1)
  intro t ht x hx
  obtain ⟨ht₁,ht'R⟩ := lt_min_iff.mp ht
  obtain ⟨ht₂,htR⟩ := lt_min_iff.mp ht'R
  obtain ⟨hx₁,hx'R⟩ := lt_min_iff.mp hx
  obtain ⟨hx₂,_⟩ := lt_min_iff.mp hx'R
  have htc : ‖(t:ℂ)‖ < ε' := by simpa using ht₂
  have hu (i : Slot) : Reflects (U (t:ℂ) i) := by
    intro z
    simpa only [show star (t:ℂ)=(t:ℂ) by simp] using
      canonical_reflects d ini hfr (rhs_reflects _ hbg) (t:ℂ) i z
  have hdiff (i : Slot) (v : RealPoint) (hv : ‖embed v‖ < min r' R) :=
    (hGrad (t:ℂ) htc (embed v) (lt_min_iff.mp hv).1).1 i
  refine ⟨?_,?_⟩
  · intro i
    apply (hd t ht₁ i x hx₁).congr_deriv
    symm
    apply restrict_program (U (t:ℂ)) t (rhs d i) (min r' R) hu
      (rhs_reflects _ hbg i) hdiff _ (collar_first_order d i) x hx'R
    intro f hf v hv
    have h := hF i f hf (t:ℂ) (embed v) (by simpa using htR.le) (lt_min_iff.mp hv).2.le
    exact (h.comp (f := fun w : Point => ((t:ℂ),w)) (analyticAt_const.prod analyticAt_id)).differentiableAt
  · intro a
    rw [physical_angular_derivative a (U (t:ℂ) .u) x (hdiff .u x hx'R)]
    exact congrArg Complex.re ((hGrad (t:ℂ) htc (embed x) hx₂).2 a)
end Treelabs.SeedCharts
