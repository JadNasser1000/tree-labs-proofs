module

public import Shirai.Dynamics
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.BigOperators
import all Shirai.HeatBath
import all Shirai.Dynamics

public section
namespace Shirai

instance : Fintype Site where
  elems := {.zero, .one, .two}
  complete i := by cases i <;> simp

theorem state_card : Fintype.card State = 8 := by
  rw [show Fintype.card State = Fintype.card Bool ^ Fintype.card Site from Fintype.card_fun]
  have h : Fintype.card Site = 3 := by decide
  norm_num [h]

/-- A point mass, also used as a singleton observable. -/
noncomputable def point (x y : State) : ℝ := by
  classical exact if x = y then 1 else 0

/-- Each entry is the M1 conditional update probability for the indicated destination. -/
noncomputable def kernel (j : Bonds) (σ τ : State) : ℝ := step j (point τ) σ

/-- Forward probability masses, from a deterministic initial configuration. -/
noncomputable def law (j : Bonds) (σ : State) : ℕ → State → ℝ
  | 0, τ => point σ τ
  | t+1, τ => ∑ η : State, law j σ t η * kernel j η τ

private theorem step_add (j : Bonds) (f g : State → ℝ) :
    step j (fun τ => f τ + g τ) = fun τ => step j f τ + step j g τ := by
  have h := step_lin₂ j 1 1 f g
  unfold lin₂ at h
  simpa only [one_mul] using h

private theorem step_scale (j : Bonds) (a : ℝ) (f : State → ℝ) :
    step j (fun τ => a * f τ) = fun τ => a * step j f τ := by
  have h := step_lin₂ j a 0 f f
  unfold lin₂ at h
  simpa only [zero_mul, add_zero] using h

private theorem step_sum (j : Bonds) (s : Finset State) (f : State → State → ℝ) :
    step j (fun τ => ∑ η ∈ s, f η τ) = fun τ => ∑ η ∈ s, step j (f η) τ := by
  classical
  induction s using Finset.induction_on with
  | empty => funext σ; simp [step, sample]
  | insert a s ha ih => simp only [Finset.sum_insert ha, step_add, ih]

theorem step_eq_kernel_sum (j : Bonds) (f : State → ℝ) (σ : State) :
    step j f σ = ∑ τ : State, kernel j σ τ * f τ := by
  classical
  have expand : f = fun η => ∑ τ : State, f τ * point τ η := by
    funext η
    simp [point, mul_ite]
  calc
    step j f σ = step j (fun η => ∑ τ : State, f τ * point τ η) σ :=
      congrArg (fun g => step j g σ) expand
    _ = ∑ τ : State, kernel j σ τ * f τ := by
      rw [step_sum]
      simp only [step_scale, kernel, mul_comm]

private theorem weight_at_pos {j : Bonds} (hj : j.ferro) (i : Site) (σ : State) (b : Bool) :
    0 < weight (j.forward i) (j.forward (prev i)) (σ (next i)) (σ (prev i)) b :=
  weight_pos (forward_pos hj i) (forward_pos hj (prev i)) _ _ b

private theorem sample_one {j : Bonds} (hj : j.ferro) (i : Site) (σ : State) :
    sample j i σ (fun _ => 1) = 1 := by
  have h := add_pos (weight_at_pos hj i σ true) (weight_at_pos hj i σ false)
  simp only [sample, mul_one, div_self (ne_of_gt h)]

private theorem step_one {j : Bonds} (hj : j.ferro) :
    step j (fun _ => 1) = fun _ => 1 := by
  funext σ
  norm_num [step, sample_one hj]

private theorem sample_nonneg {j : Bonds} (hj : j.ferro) (i : Site) (σ : State)
    {f : State → ℝ} (hf : ∀ τ, 0 ≤ f τ) : 0 ≤ sample j i σ f := by
  have ht := (weight_at_pos hj i σ true).le
  have hff := (weight_at_pos hj i σ false).le
  exact div_nonneg (add_nonneg (mul_nonneg ht (hf _)) (mul_nonneg hff (hf _))) (add_nonneg ht hff)

private theorem kernel_nonneg {j : Bonds} (hj : j.ferro) (σ τ : State) : 0 ≤ kernel j σ τ := by
  have hf : ∀ η, 0 ≤ point τ η := by intro η; classical unfold point; split <;> norm_num
  exact div_nonneg (add_nonneg (add_nonneg (sample_nonneg hj .zero σ hf)
    (sample_nonneg hj .one σ hf)) (sample_nonneg hj .two σ hf)) (by norm_num)

theorem law_nonneg {j : Bonds} (hj : j.ferro) (σ : State) (t : ℕ) (τ : State) :
    0 ≤ law j σ t τ := by
  induction t generalizing τ with
  | zero => classical simp only [law, point]; split <;> norm_num
  | succ t ih => exact Finset.sum_nonneg fun η _ => mul_nonneg (ih η) (kernel_nonneg hj η τ)

/-- Exact forward/backward duality for every observable, time and starting state. -/
theorem law_expectation (j : Bonds) (σ : State) (f : State → ℝ) (t : ℕ) :
    ∑ τ : State, law j σ t τ * f τ = (step j)^[t] f σ := by
  classical
  induction t generalizing f with
  | zero => simp [law, point, ite_mul]
  | succ t ih =>
    simp only [law, Finset.sum_mul, Function.iterate_succ_apply]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum, ← step_eq_kernel_sum]
    exact ih (step j f)

theorem law_total {j : Bonds} (hj : j.ferro) (σ : State) (t : ℕ) :
    ∑ τ : State, law j σ t τ = 1 := by
  have h := law_expectation j σ (fun _ => 1) t
  simpa only [mul_one, Function.iterate_fixed (f := step j) (step_one hj)] using h

/-- The physical expectation in the forward eight-state law, on the compressed site clock. -/
theorem allPlus_expectation_eq_lazy {j : Bonds} (hj : j.ferro) (t : ℕ) (i : Site) :
    ∑ τ : State, law j allPlus t τ * spin i τ = (lazyRow j)^[t] (fun _ => 1) i :=
  (law_expectation j allPlus (spin i) t).trans (physicalMean_eq_lazy hj t i)

/-- At zero couplings a spin retains its mean precisely when the chosen site is elsewhere. -/
theorem zero_bond_all_times (t : ℕ) (i : Site) :
    ∑ τ : State, law ⟨1, 1, 1⟩ allPlus t τ * spin i τ = (2/3 : ℝ)^t := by
  have hj : (Bonds.mk 1 1 1).ferro := ⟨le_rfl, le_rfl, le_rfl⟩
  rw [allPlus_expectation_eq_lazy hj]
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have zeroNext (k : Site) : qNext ⟨1,1,1⟩ k = 0 := by
      cases k <;> norm_num [qNext, coeff, Bonds.forward, prev]
    have zeroPrev (k : Site) : qPrev ⟨1,1,1⟩ k = 0 := by
      cases k <;> norm_num [qPrev, coeff, Bonds.forward, prev]
    simp only [lazyRow, lin₂, qRow, zeroNext, zeroPrev, zero_mul, add_zero, mul_zero, ih,
      pow_succ, mul_comm (2/3 : ℝ)]

end Shirai
