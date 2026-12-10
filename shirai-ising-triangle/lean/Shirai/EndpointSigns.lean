module

public import Shirai.ClearedSigns
public import Shirai.GapSigns
import all Shirai.ClearedSigns
import all Shirai.LagNumerators
import all Shirai.EdgeDerivative
import all Shirai.RowDerivative
import all Shirai.HeatBath
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

public section
namespace Shirai.Certificate

private noncomputable def rowEntry (a b c : ℝ) : Site → Jet
  | .zero => ⟨rowFrac (a * b), (2 / (a * b + 1)^2) * b⟩
  | .one => ⟨rowFrac (a * c), (2 / (a * c + 1)^2) * c⟩
  | .two => Jet.fixed (rowFrac (b * c))

private theorem time_one_entry {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (i : Site) :
    powerJet b c a 1 i = rowEntry a b c i := by
  apply jet_eq
  · rw [(power_tracks ha hb hc 1 i).1, power_one_positive ha hb hc i]
    cases i <;> simp [rowEntry, incidentProduct, along, Bonds.forward, prev, Jet.fixed, mul_comm c a]
  · rw [← (power01_hasDerivAt ha hb hc 1 i).deriv, (power01_one_hasDerivAt ha hb hc i).deriv]
    cases i <;> simp [rowEntry, incidentProduct, along, Bonds.forward, prev, incidentJet, productSlope,
      Jet.times, Jet.fixed, mul_comm c a]

noncomputable def endpointScale (a u v : ℝ) := (den a u)^2 * (a * v + 1)^2 * (u * v + 1)

theorem endpointScale_pos {a u v : ℝ} (ha : 0 < a) (hu : 0 < u) (hv : 0 < v) :
    0 < endpointScale a u v := by
  have h := den_pos ha hu
  unfold endpointScale
  positivity

/-- The endpoint numerators are derived separately from their labeled M3 site jets. -/
theorem endpoint_derivatives_scaled {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    deriv (power01 b c 2 .zero) a * endpointScale a b c = endTop a b c ∧
    deriv (power01 b c 2 .one) a * endpointScale a c b = endTop a c b := by
  have h₀ := (den_pos ha hb).ne'
  have h₁ := (den_pos ha hc).ne'
  have hab := (add_pos (mul_pos ha hb) zero_lt_one).ne'
  have hac := (add_pos (mul_pos ha hc) zero_lt_one).ne'
  have hbc := (add_pos (mul_pos hb hc) zero_lt_one).ne'
  constructor
  · rw [(power01_hasDerivAt ha hb hc 2 .zero).deriv, powerJet]
    simp only [next_entry, prev_entry, time_one_entry ha hb hc, rowEntry, next, prev,
      forwardEntry, backwardEntry, direct, reverse, Jet.plus, Jet.times, Jet.fixed, endpointScale,
      endTop, rowFrac]
    field_simp [h₀, hac, hbc]
    ring
  · rw [(power01_hasDerivAt ha hb hc 2 .one).deriv, powerJet]
    simp only [next_entry, prev_entry, time_one_entry ha hb hc, rowEntry, next, prev,
      forwardEntry, backwardEntry, direct, reverse, Jet.plus, Jet.times, Jet.fixed, endpointScale,
      endTop, rowFrac, mul_comm c b]
    field_simp [h₁, hab, hbc]
    ring

end Shirai.Certificate

namespace Shirai
open Certificate

theorem endpoints_second_nonneg {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    0 ≤ deriv (power01 b c 2 .zero) a ∧ 0 ≤ deriv (power01 b c 2 .one) a := by
  have h₀ : 0 < a := by linarith
  have h₁ : 0 < b := by linarith
  have h₂ : 0 < c := by linarith
  obtain ⟨zeroScaled, oneScaled⟩ := endpoint_derivatives_scaled h₀ h₁ h₂
  constructor
  · apply nonneg_of_mul_nonneg_left _ (endpointScale_pos h₀ h₁ h₂)
    rw [zeroScaled]
    exact endpoint_top_nonneg ha hb hc
  · apply nonneg_of_mul_nonneg_left _ (endpointScale_pos h₀ h₂ h₁)
    rw [oneScaled]
    exact endpoint_top_nonneg ha hc hb

end Shirai
