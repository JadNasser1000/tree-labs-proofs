module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

public section
namespace Shirai
namespace Certificate

noncomputable def den (a u : ℝ) := (a + u) * (a * u + 1)
noncomputable def num (a u : ℝ) := u * (a^2 - 1)
noncomputable def revNum (a u : ℝ) := a * (u^2 - 1)
noncomputable def denSlope (a u : ℝ) := a * u + 1 + (a + u) * u
noncomputable def top (a u : ℝ) := (2 * a * u) * den a u - num a u * denSlope a u
noncomputable def revTop (a u : ℝ) := (u^2 - 1) * den a u - revNum a u * denSlope a u

/-- Cycle derivative numerators with common positive scale D_ab² D_ac² D_bc. -/
noncomputable def topA (a b c : ℝ) :=
  den b c * (top a b * num a c * den a c + num a b * den a b * top a c) +
  revTop a c * revNum b c * (den a b)^2 + num b c * revTop a b * (den a c)^2

noncomputable def topB (a b c : ℝ) :=
  num b c * (top a b * revNum a c * den a c + num a b * den a b * revTop a c) +
  revNum b c * (revTop a b * num a c * den a c + revNum a b * den a b * top a c)

noncomputable def floorTop (a b c p : ℝ) :=
  (p - 1) * topA a b c + (p + 1) * topB a b c

/-- Numerator for the time-two derivative at the endpoint incident to edges a and b. -/
noncomputable def endTop (a b c : ℝ) :=
  top a b * (a * c - 1) * (a * c + 1) * (b * c + 1) +
  num a b * den a b * (2 * c) * (b * c + 1) +
  revTop a b * (b * c - 1) * (a * c + 1)^2

end Certificate
end Shirai
