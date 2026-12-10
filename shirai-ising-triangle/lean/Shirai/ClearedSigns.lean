module

public import Shirai.EdgeMonotonicity
public import Shirai.LagNumerators
import all Shirai.LagNumerators
import all Shirai.EdgeDerivative
import all Shirai.RowDerivative
import all Shirai.HeatBath
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

public section
namespace Shirai.Certificate

set_option maxHeartbeats 2000000

theorem den_pos {a u : ℝ} (ha : 0 < a) (hu : 0 < u) : 0 < den a u := by
  unfold den
  positivity

private noncomputable def direct (a u : ℝ) : Jet :=
  ⟨num a u / den a u, top a u / (den a u)^2⟩

private noncomputable def reverse (a u : ℝ) : Jet :=
  ⟨revNum a u / den a u, revTop a u / (den a u)^2⟩

private theorem jet_eq {x y : Jet} (h : x.val = y.val) (k : x.slope = y.slope) : x = y := by
  cases x; cases y; congr

private theorem direct_eq (a u : ℝ) :
    coeffJet ⟨a, 1⟩ (.fixed u) = direct a u := by
  apply jet_eq <;> simp [coeffJet, direct, Jet.fixed, Jet.over, Jet.plus, Jet.minus, Jet.times,
    den, num, top, denSlope] <;> ring

private theorem reverse_eq (a u : ℝ) :
    coeffJet (.fixed u) ⟨a, 1⟩ = reverse a u := by
  apply jet_eq <;> simp [coeffJet, reverse, Jet.fixed, Jet.over, Jet.plus, Jet.minus, Jet.times,
    den, revNum, revTop, denSlope, add_comm u a, mul_comm u a] <;> ring

private theorem fixed_eq (b c : ℝ) :
    coeffJet (.fixed b) (.fixed c) = .fixed (num b c / den b c) := by
  apply jet_eq <;> simp [coeffJet, Jet.fixed, Jet.over, Jet.plus, Jet.minus, Jet.times,
    den, num, pow_two]

private noncomputable def forwardEntry (a b c : ℝ) : Site → Jet
  | .zero => direct a b
  | .one => reverse a c
  | .two => .fixed (num b c / den b c)

private noncomputable def backwardEntry (a b c : ℝ) : Site → Jet
  | .zero => reverse a b
  | .one => direct a c
  | .two => .fixed (revNum b c / den b c)

private theorem next_entry (a b c : ℝ) (i : Site) : nextJet b c a i = forwardEntry a b c i := by
  cases i
  · exact direct_eq a b
  · exact reverse_eq a c
  · exact fixed_eq b c

private theorem prev_entry (a b c : ℝ) (i : Site) : prevJet b c a i = backwardEntry a b c i := by
  cases i
  · exact reverse_eq a b
  · exact direct_eq a c
  · change coeffJet (.fixed c) (.fixed b) = _
    rw [fixed_eq]
    simp only [backwardEntry, revNum, num, den, mul_comm c b, add_comm c b]

noncomputable def lagScale (a b c : ℝ) := (den a b)^2 * (den a c)^2 * den b c

theorem lagScale_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 0 < lagScale a b c :=
  mul_pos (mul_pos (pow_pos (den_pos ha hb) _) (pow_pos (den_pos ha hc) _)) (den_pos hb hc)

/-- Both cleared derivatives are attached to their actual M3 differentiable functions. -/
theorem cycle_derivatives_scaled {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    deriv (fun t => cycleA (along b c t)) a * lagScale a b c = topA a b c ∧
    deriv (fun t => cycleB (along b c t)) a * lagScale a b c = topB a b c := by
  rw [(cycleA_hasDerivAt ha hb hc).deriv, (cycleB_hasDerivAt ha hb hc).deriv]
  have h₀ := (den_pos ha hb).ne'
  have h₁ := (den_pos ha hc).ne'
  have h₂ := (den_pos hb hc).ne'
  constructor
  · simp only [cycleAJet, next_entry, prev_entry, forwardEntry, backwardEntry, direct, reverse,
      Jet.plus, Jet.times, Jet.fixed, lagScale, topA]
    field_simp [h₀, h₁, h₂]
    ring
  · simp only [cycleBJet, next_entry, prev_entry, forwardEntry, backwardEntry, direct, reverse,
      Jet.plus, Jet.times, Jet.fixed, lagScale, topB]
    field_simp [h₀, h₁, h₂]
    ring

end Shirai.Certificate
