module

public import Shirai.HeatBath
import all Shirai.HeatBath
import Mathlib.Tactic.NormNum
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

public section
namespace Shirai

/-- A two-term linear combination of real observables. -/
noncomputable def lin₂ {S : Type*} (a b : ℝ) (f g : S → ℝ) : S → ℝ :=
  fun s => a * f s + b * g s

private theorem sample_lin₂ (j : Bonds) (i : Site) (σ : State) (a b : ℝ) (f g : State → ℝ) :
    sample j i σ (lin₂ a b f g) = a * sample j i σ f + b * sample j i σ g := by
  simp only [sample, lin₂]
  ring

theorem step_lin₂ (j : Bonds) (a b : ℝ) (f g : State → ℝ) :
    step j (lin₂ a b f g) = lin₂ a b (step j f) (step j g) := by
  funext σ
  simp only [step, sample_lin₂, lin₂]
  ring

theorem iterate_lin₂ {S : Type*} (T : (S → ℝ) → S → ℝ)
    (h : ∀ a b f g, T (lin₂ a b f g) = lin₂ a b (T f) (T g))
    (t : ℕ) (a b : ℝ) (f g : S → ℝ) :
    T^[t] (lin₂ a b f g) = lin₂ a b (T^[t] f) (T^[t] g) := by
  induction t with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, h]

noncomputable def qNext (j : Bonds) (i : Site) : ℝ :=
  coeff (j.forward i) (j.forward (prev i))

noncomputable def qPrev (j : Bonds) (i : Site) : ℝ :=
  coeff (j.forward (prev i)) (j.forward i)

/-- Row action of Q on site vectors with zero diagonal. -/
noncomputable def qRow (j : Bonds) (u : Site → ℝ) (i : Site) : ℝ :=
  qNext j i * u (next i) + qPrev j i * u (prev i)

/-- The physical site operator (2I+Q)/3. -/
noncomputable def lazyRow (j : Bonds) (u : Site → ℝ) : Site → ℝ :=
  lin₂ (2/3) (1/3) u (qRow j u)

/-- Repeated backward updates of the actual kernel, evaluated at all plus. -/
noncomputable def physicalMean (j : Bonds) (t : ℕ) (i : Site) : ℝ :=
  (step j)^[t] (spin i) allPlus

private theorem spin_after_one {j : Bonds} (hj : j.ferro) (i : Site) :
    step j (spin i) = lin₂ (2/3) (1/3) (spin i)
      (lin₂ (qNext j i) (qPrev j i) (spin (next i)) (spin (prev i))) := by
  funext σ
  rw [step_spin hj]
  simp only [qNext, qPrev, lin₂]
  ring

/-- The compression holds for any deterministic starting configuration. -/
theorem iterate_step_spin {j : Bonds} (hj : j.ferro) (t : ℕ) (i : Site) (σ : State) :
    (step j)^[t] (spin i) σ = (lazyRow j)^[t] (fun k => spin k σ) i := by
  induction t generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, spin_after_one hj,
      iterate_lin₂ _ (step_lin₂ j), iterate_lin₂ _ (step_lin₂ j),
      Function.iterate_succ_apply' (lazyRow j)]
    simp only [lazyRow, qRow, lin₂, ih]

theorem physicalMean_eq_lazy {j : Bonds} (hj : j.ferro) (t : ℕ) (i : Site) :
    physicalMean j t i = (lazyRow j)^[t] (fun _ => 1) i :=
  iterate_step_spin hj t i allPlus

private theorem lazy_lin₂ (j : Bonds) (a b : ℝ) (u v : Site → ℝ) :
    lazyRow j (lin₂ a b u v) = lin₂ a b (lazyRow j u) (lazyRow j v) := by
  funext i
  simp only [lazyRow, qRow, lin₂]
  ring

/-- Pascal recursion on a sequence of non-lazy powers, starting at index k. -/
noncomputable def mixture (u : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => u k
  | t+1, k => (2/3) * mixture u t k + (1/3) * mixture u t (k+1)

theorem lazy_eq_mixture (j : Bonds) (u : Site → ℝ) (t k : ℕ) (i : Site) :
    (lazyRow j)^[t] ((qRow j)^[k] u) i =
      mixture (fun n => (qRow j)^[n] u i) t k := by
  induction t generalizing k with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    change (lazyRow j)^[t] (lin₂ (2/3) (1/3) ((qRow j)^[k] u)
      (qRow j ((qRow j)^[k] u))) i = _
    rw [← Function.iterate_succ_apply' (qRow j), iterate_lin₂ _ (lazy_lin₂ j)]
    simp only [lin₂, mixture, ih]

theorem mixture_mono {u v : ℕ → ℝ} (huv : ∀ k, u k ≤ v k) (t k : ℕ) :
    mixture u t k ≤ mixture v t k := by
  induction t generalizing k with
  | zero => exact huv k
  | succ t ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (ih k) (by norm_num))
      (mul_le_mul_of_nonneg_left (ih (k+1)) (by norm_num))

/-- To compare physical means at site i, only the non-lazy power values at i are needed. -/
theorem physicalMean_le_of_powers {j j' : Bonds} (hj : j.ferro) (hj' : j'.ferro) (i : Site)
    (hp : ∀ n, (qRow j)^[n] (fun _ => 1) i ≤ (qRow j')^[n] (fun _ => 1) i) (t : ℕ) :
    physicalMean j t i ≤ physicalMean j' t i := by
  rw [physicalMean_eq_lazy hj, physicalMean_eq_lazy hj']
  simpa only [← lazy_eq_mixture, Function.iterate_zero, id_eq] using
    (mixture_mono hp t 0)

end Shirai
