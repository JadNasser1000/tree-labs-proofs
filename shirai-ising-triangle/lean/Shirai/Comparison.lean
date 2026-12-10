module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace Shirai

open Filter Topology

/-- Endpoint checks on the undivided interval remain valid when the older value is zero. -/
theorem lag_nonneg {u v s p q : ℝ} (hu : 0 ≤ u) (hlo : s * u ≤ v)
    (hhi : v ≤ u) (hatOne : 0 ≤ p + q) (hatS : 0 ≤ s * p + q) :
    0 ≤ p * v + q * u := by
  by_cases hp : 0 ≤ p
  · calc
      0 ≤ (s * p + q) * u := mul_nonneg hatS hu
      _ = p * (s * u) + q * u := by ring
      _ ≤ p * v + q * u := add_le_add (mul_le_mul_of_nonneg_left hlo hp) le_rfl
  · calc
      0 ≤ (p + q) * u := mul_nonneg hatOne hu
      _ = p * u + q * u := add_mul _ _ _
      _ ≤ p * v + q * u := add_le_add (mul_le_mul_of_nonpos_left hhi (le_of_not_ge hp)) le_rfl

/-- Differentiate a third-order recurrence at one real parameter, with all signs
and both lag bounds imposed only at that parameter. The recurrence itself holds
on a neighborhood, permitting rational continuations at boundary couplings. -/
theorem recurrence_deriv_nonneg (v : ℕ → ℝ → ℝ) (A B : ℝ → ℝ) (x s p q d₁ d₂ : ℝ)
    (hA : HasDerivAt A p x) (hB : HasDerivAt B q x)
    (hA₀ : 0 ≤ A x) (hB₀ : 0 ≤ B x)
    (hrec : ∀ n, v (n + 3) =ᶠ[𝓝 x] A * v (n + 1) + B * v n)
    (hv : ∀ n, 0 ≤ v n x)
    (hlo : ∀ n, s * v n x ≤ v (n + 1) x)
    (hhi : ∀ n, v (n + 1) x ≤ v n x)
    (hatOne : 0 ≤ p + q) (hatS : 0 ≤ s * p + q)
    (h₀ : HasDerivAt (v 0) 0 x)
    (h₁ : HasDerivAt (v 1) d₁ x) (hd₁ : 0 ≤ d₁)
    (h₂ : HasDerivAt (v 2) d₂ x) (hd₂ : 0 ≤ d₂) :
    ∀ n, HasDerivAt (v n) (deriv (v n) x) x ∧ 0 ≤ deriv (v n) x := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => rw [h₀.deriv]; exact ⟨h₀, le_rfl⟩
    | 1 => rw [h₁.deriv]; exact ⟨h₁, hd₁⟩
    | 2 => rw [h₂.deriv]; exact ⟨h₂, hd₂⟩
    | n + 3 =>
      obtain ⟨hOld, hOldSign⟩ := ih n (by omega)
      obtain ⟨hNew, hNewSign⟩ := ih (n + 1) (by omega)
      have hStep := ((hA.mul hNew).add (hB.mul hOld)).congr_of_eventuallyEq (hrec n)
      rw [hStep.deriv]
      refine ⟨hStep, ?_⟩
      have hLag := lag_nonneg (hv n) (hlo n) (hhi n) hatOne hatS
      linarith only [hLag, mul_nonneg hA₀ hNewSign, mul_nonneg hB₀ hOldSign]

end Shirai
