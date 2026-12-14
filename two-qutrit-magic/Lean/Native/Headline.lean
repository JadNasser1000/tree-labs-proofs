import Compare
import R3.Instance

/-! The headline only needs entanglement_advantage, which is unconditional.
For the assertion that this example maximizes magic globally, see the
extra, explicit Boolean hypothesis in sharp_gain_of_check. -/
noncomputable section
namespace R3.Magic

def allValues : Set ℝ := {m | ∃ z : State, energy z = 1 ∧ magic2 z = m}

theorem example_beats_all_products :
    ∃ z : State, energy z = 1 ∧
    (∀ v w : Single, weight1 v = 1 → weight1 w = 1 → z ≠ tensor3 v w) ∧
    (∀ m ∈ separableValues, m < magic2 z) ∧
    (∃ b, IsGreatest separableValues b ∧ 0 < b ∧
      1261/100 < 100 * (magic2 z / b - 1) ∧
      100 * (magic2 z / b - 1) < 1262/100) := by
  obtain ⟨z,hz,he⟩ := attain3
  have hp : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hm : Real.log 4 < magic2 z := by
    rw [magic2_at_sharp he]
    apply Real.log_lt_log (by norm_num)
    norm_num
  refine ⟨z,hz,?_,fun m h => (product_magic_max.2 h).trans_lt hm,
    Real.log 4,product_magic_max,hp,?_⟩
  · intro v w hv hw eq
    exact lt_irrefl _ ((product_magic_max.2
      (show magic2 z ∈ separableValues from ⟨v,w,hv,hw,by rw [eq]⟩)).trans_lt hm)
  · rw [magic2_at_sharp he]
    exact gain_percent

theorem sharp_gain_of_check (h : Certificate.R4.fullCheck = true) :
    IsGreatest allValues (Real.log (81/17)) ∧
    IsGreatest separableValues (Real.log 4) ∧
    1261/100 < 100 * (Real.log (81/17) / Real.log 4 - 1) ∧
    100 * (Real.log (81/17) / Real.log 4 - 1) < 1262/100 :=
  ⟨qutrit_entropy_iff.mp (Certificate.R4.implication h), product_magic_max, gain_percent⟩

end R3.Magic
#print axioms R3.Magic.example_beats_all_products
#print axioms R3.Magic.sharp_gain_of_check
#check R3.Magic.example_beats_all_products
#check R3.Magic.sharp_gain_of_check
