import Join
import ColumnsAll
import Val
import Headline
import R3.Consequences

namespace R3.Magic
set_option maxHeartbeats 1000000
set_option maxRecDepth 1500

/-- The unrestricted pure two-qutrit inequality, using Lean's native evaluator. -/
theorem qutrit_bound : QutritClaim := Q6.join_checks Q6.allColumns Q6.valOk

theorem qutrit_minimum :
    IsLeast {x : ℝ | ∃ z : State, energy z = 1 ∧ purity z = x} (17 / 81) :=
  claim_iff_least.mp qutrit_bound

theorem qutrit_maximum :
    IsGreatest allValues (Real.log (81 / 17)) :=
  qutrit_entropy_iff.mp qutrit_bound

theorem exact_comparison :
    IsGreatest allValues (Real.log (81/17)) ∧
    IsGreatest separableValues (Real.log 4) ∧
    1261/100 < 100 * (Real.log (81/17) / Real.log 4 - 1) ∧
    100 * (Real.log (81/17) / Real.log 4 - 1) < 1262/100 :=
  ⟨qutrit_maximum, product_magic_max, gain_percent⟩

#print QutritClaim
#check qutrit_bound
#check qutrit_minimum
#check qutrit_maximum
#check exact_comparison
#print axioms Q6.sound
#print axioms qutrit_bound
#print axioms qutrit_minimum
#print axioms qutrit_maximum
#print axioms exact_comparison
end R3.Magic
