import TrustBoundary
import Final

namespace TrustBoundary
open R3.Magic

theorem tables : TablesPass :=
  ⟨Q6.colorOk, Q6.aff, Q6.quadOk, Q6.sixOk, Q6.tenOk, Q6.routeOk,
    Q6.allColumns, Q6.valOk⟩

theorem exact_maximum :
    IsGreatest {m : ℝ | ∃ z : State, energy z = 1 ∧ -Real.log (eq20 z) = m}
      (Real.log (81/17)) := (extrema tables).2

#print axioms tables
#print axioms exact_maximum
#check exact_maximum
end TrustBoundary
