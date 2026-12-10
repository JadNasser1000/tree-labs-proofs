module

public import Shirai.ClearedSigns
public import Shirai.GapSigns
import all Shirai.LagNumerators
import all Shirai.RowDerivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

public section
namespace Shirai
open Certificate

theorem lag_one_nonneg {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    0 ≤ deriv (fun t => cycleA (along b c t)) a + deriv (fun t => cycleB (along b c t)) a := by
  have h₀ : 0 < a := by linarith
  have h₁ : 0 < b := by linarith
  have h₂ : 0 < c := by linarith
  obtain ⟨hA, hB⟩ := cycle_derivatives_scaled h₀ h₁ h₂
  apply nonneg_of_mul_nonneg_left _ (lagScale_pos h₀ h₁ h₂)
  rw [add_mul, hA, hB]
  exact lag_one_top_nonneg ha hb hc

private theorem lag_at_product {a b c p : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hp : 0 < p)
    (h : 0 ≤ floorTop a b c p) :
    0 ≤ rowFrac p * deriv (fun t => cycleA (along b c t)) a + deriv (fun t => cycleB (along b c t)) a := by
  obtain ⟨hA, hB⟩ := cycle_derivatives_scaled ha hb hc
  have hden := add_pos hp zero_lt_one
  apply nonneg_of_mul_nonneg_left _ (mul_pos hden (lagScale_pos ha hb hc))
  calc
    0 ≤ floorTop a b c p := h
    _ = _ := by
      rw [floorTop, ← hA, ← hB, rowFrac]
      field_simp [hden.ne']

theorem lag_floor_nonneg {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    0 ≤ rowFloor (along b c a) * deriv (fun t => cycleA (along b c t)) a +
      deriv (fun t => cycleB (along b c t)) a := by
  have h₀ : 0 < a := by linarith
  have h₁ : 0 < b := by linarith
  have h₂ : 0 < c := by linarith
  obtain ⟨ab, ac, bc⟩ := rowFloor_ordered_cones ha hb hc
  have ab' := lag_at_product h₀ h₁ h₂ (mul_pos h₀ h₁) (floor_top_ab_nonneg ha hb hc)
  have ac' := lag_at_product h₀ h₁ h₂ (mul_pos h₀ h₂) (floor_top_ac_nonneg ha hb hc)
  have bc' := lag_at_product h₀ h₁ h₂ (mul_pos h₁ h₂) (floor_top_bc_nonneg ha hb hc)
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · rwa [ab (hab.trans hbc) hbc]
    · rwa [ac hab hcb]
  · rcases le_total a c with hac | hca
    · rwa [ab hac (hba.trans hac)]
    · rwa [bc hba hca]

end Shirai
