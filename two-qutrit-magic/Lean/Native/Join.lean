import Link
import Aux
import Route

namespace Q6
open R3.Magic
set_option maxHeartbeats 1500000
set_option maxRecDepth 1600
theorem join_checks (hs : ∀ j : J, compareRow tri.toUTF8 (lines src) (lines tgt) j = true)
    (hv : verify ds tgt ws qs xs ys = true) : QutritClaim := by
  apply sound ds tri src tgt ws colorOk aff _ hs
  · rw [quadOk,sixOk,tenOk]
    exact hv
  · rw [tenOk]
    exact routeOk

#print axioms join_checks
end Q6
