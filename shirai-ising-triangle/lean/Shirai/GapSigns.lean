module

public import Shirai.LagNumerators
import all Shirai.LagNumerators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

public section
namespace Shirai.Certificate

set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

/-- A simultaneous shift of the three independent variables on the full physical orthant. -/
private theorem gap_form {a : ℝ} (ha : 1 ≤ a) : ∃ x : ℝ, 0 ≤ x ∧ a = 1 + x :=
  ⟨a - 1, sub_nonneg.mpr ha, by ring⟩

theorem lag_one_top_nonneg {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    0 ≤ topA a b c + topB a b c := by
  obtain ⟨x, hx, rfl⟩ := gap_form ha
  obtain ⟨y, hy, rfl⟩ := gap_form hb
  obtain ⟨z, hz, rfl⟩ := gap_form hc
  unfold topA topB top revTop denSlope den num revNum
  ring_nf
  positivity

theorem floor_top_ab_nonneg {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    0 ≤ floorTop a b c (a * b) := by
  obtain ⟨x, hx, rfl⟩ := gap_form ha
  obtain ⟨y, hy, rfl⟩ := gap_form hb
  obtain ⟨z, hz, rfl⟩ := gap_form hc
  unfold floorTop topA topB top revTop denSlope den num revNum
  ring_nf
  positivity

theorem floor_top_ac_nonneg {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    0 ≤ floorTop a b c (a * c) := by
  obtain ⟨x, hx, rfl⟩ := gap_form ha
  obtain ⟨y, hy, rfl⟩ := gap_form hb
  obtain ⟨z, hz, rfl⟩ := gap_form hc
  unfold floorTop topA topB top revTop denSlope den num revNum
  ring_nf
  positivity

theorem floor_top_bc_nonneg {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    0 ≤ floorTop a b c (b * c) := by
  obtain ⟨x, hx, rfl⟩ := gap_form ha
  obtain ⟨y, hy, rfl⟩ := gap_form hb
  obtain ⟨z, hz, rfl⟩ := gap_form hc
  unfold floorTop topA topB top revTop denSlope den num revNum
  ring_nf
  positivity

theorem endpoint_top_nonneg {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    0 ≤ endTop a b c := by
  obtain ⟨x, hx, rfl⟩ := gap_form ha
  obtain ⟨y, hy, rfl⟩ := gap_form hb
  obtain ⟨z, hz, rfl⟩ := gap_form hc
  unfold endTop top revTop denSlope den num revNum
  ring_nf
  positivity

end Shirai.Certificate
