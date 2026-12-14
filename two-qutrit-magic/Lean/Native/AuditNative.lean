import Final

open R3.Magic

-- Restate the target using the original definitions, with no checker hypothesis.
example (z : State) (hz : energy z = 1) : 17 / 81 ≤ purity z := qutrit_bound z hz

example : IsLeast {x : ℝ | ∃ z : State, energy z = 1 ∧ purity z = x} (17 / 81) :=
  qutrit_minimum

example : IsGreatest {m : ℝ | ∃ z : State, energy z = 1 ∧ magic2 z = m}
    (Real.log (81 / 17)) := qutrit_maximum

#print R3.Magic.qutrit_bound
#print R3.Magic.QutritClaim
#print R3.Magic.purity
#print R3.Magic.spectrum
#print R3.Magic.magic2
#print axioms Q6.sound
#print axioms Q6.routeOk
#print axioms Q6.valOk
#print axioms Q6.allColumns
#print axioms R3.Magic.qutrit_bound
#print axioms R3.Magic.qutrit_minimum
#print axioms R3.Magic.qutrit_maximum
#print axioms R3.Magic.exact_comparison
#print axioms R3.Magic.example_beats_all_products

