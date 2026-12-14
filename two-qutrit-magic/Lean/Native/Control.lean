import CData
namespace Q6
set_option maxHeartbeats 0
-- Negative control. Inserting a single zero entry in place of the first
-- expected vector must fail even though all the inputs for that expansion agree.
theorem bad_column_rejected : part tri src ("0\n" ++ tgt) 0 1 = false := by native_decide
#print axioms bad_column_rejected
end Q6

