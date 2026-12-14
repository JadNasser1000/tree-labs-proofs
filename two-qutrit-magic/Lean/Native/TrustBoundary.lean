import Link
import CData
import Gain
import R3.Consequences

/- Independent spelling of Eqs. (16)-(20) in Knipfer et al.
   For W = X^a Z^b, use the index of the incoming basis vector x.
   The outgoing index in the bra is x + a. -/
open Finset ComplexConjugate R3.Magic
noncomputable section
namespace TrustBoundary

def xz (z : State) (a b : Point 3) : ℂ :=
  ∑ x : Point 3, conj (z (x + a)) *
    (ZMod.stdAddChar (b.1*x.1) * ZMod.stdAddChar (b.2*x.2)) * z x

def eq20 (z : State) : ℝ :=
  (∑ a : Point 3, ∑ b : Point 3, ‖xz z a b‖ ^ 4) / 9

theorem overlap (z : State) (a b : Point 3) : xz z a b = conj (amp z a (-b)) := by
  unfold xz amp
  rw [map_sum]
  apply sum_congr rfl
  intro x _
  have h : conj (phase x (-b)) =
      ZMod.stdAddChar (b.1*x.1) * ZMod.stdAddChar (b.2*x.2) := by
    rw [phase,char_conj]
    simp only [dot,Prod.fst_neg,Prod.snd_neg,mul_neg,← neg_add,neg_neg,
      AddChar.map_add_eq_mul,mul_comm x.1 b.1,mul_comm x.2 b.2]
  rw [map_mul (starRingEnd ℂ), h, map_mul (starRingEnd ℂ)]
  simp only [starRingEnd_apply, star_star]
  ring

theorem same_quantity (z : State) : eq20 z = purity z := by
  unfold eq20
  conv_rhs => rw [purity, Fintype.sum_prod_type]
  simp only [R3.Magic.spectrum, overlap, Complex.norm_conj, ← pow_mul]
  rw [show ((3:ℕ):ℝ)^2 = 9 by norm_num]
  apply congrArg (· / (9:ℝ))
  apply sum_congr rfl
  intro a _
  exact Equiv.sum_comp (Equiv.neg (Point 3)) (fun b => ‖amp z a b‖ ^ 4)

open Q6 R3.Magic.Certificate
set_option maxHeartbeats 1500000
set_option maxRecDepth 1600

/-- The entire input from the computations, stated with the concrete tables. -/
structure TablesPass : Prop where
  colors : classes = true
  affine : ∀ g : Fin 729, affineTest (image g) = true
  quad : quadList = qs
  six : codeList 6 = xs
  ten : codeList 10 = ys
  routes : checkRoutes ds tri (ys.map Prod.fst) = true
  columns : ∀ j : J, compareRow tri.toUTF8 (lines src) (lines tgt) j = true
  identity : verify ds tgt ws qs xs ys = true

theorem bound (h : TablesPass) : QutritClaim := by
  apply Q6.sound ds tri src tgt ws h.colors h.affine _ h.columns
  · rw [h.quad, h.six, h.ten]
    exact h.identity
  · rw [h.ten]
    exact h.routes

theorem attained : ∃ z : State, energy z = 1 ∧ eq20 z = 17/81 := by
  simp only [same_quantity]
  exact attain3

theorem extrema (h : TablesPass) :
    IsLeast {x : ℝ | ∃ z : State, energy z = 1 ∧ eq20 z = x} (17/81) ∧
    IsGreatest {m : ℝ | ∃ z : State, energy z = 1 ∧ -Real.log (eq20 z) = m}
      (Real.log (81/17)) := by
  simp only [same_quantity]
  exact ⟨claim_iff_least.mp (bound h), qutrit_entropy_iff.mp (bound h)⟩

theorem counterexample_forces_failed_check (z : State) (hz : energy z = 1)
    (better : Real.log (81/17) < -Real.log (eq20 z)) : ¬ TablesPass := by
  intro h
  exact (not_lt_of_ge ((extrema h).2.2 ⟨z,hz,rfl⟩)) better

#print axioms same_quantity
#print axioms attained
#print axioms Q6.sound
#print axioms bound
#print axioms extrema
#print axioms counterexample_forces_failed_check
end TrustBoundary
