import Final

/- Independent spelling of Eqs. (16)-(20) in Knipfer et al.
   For W = X^a Z^b, use the index of the incoming basis vector x.
   The outgoing index in the bra is x + a. -/
open Finset ComplexConjugate R3.Magic
noncomputable section
namespace ConventionReview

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

theorem eq20_min : IsLeast {x : ℝ | ∃ z : State, energy z = 1 ∧ eq20 z = x} (17/81) := by
  simp only [same_quantity]
  exact qutrit_minimum

theorem eq19_max : IsGreatest
    {m : ℝ | ∃ z : State, energy z = 1 ∧ -Real.log (eq20 z) = m}
    (Real.log (81/17)) := by
  simp only [same_quantity]
  exact qutrit_maximum

#print axioms same_quantity
#print axioms eq20_min
#print axioms eq19_max
#check eq19_max
end ConventionReview

