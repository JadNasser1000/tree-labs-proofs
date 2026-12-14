import CData
set_option maxHeartbeats 0
set_option maxRecDepth 5000
namespace Q6
theorem block9 : part tri src tgt 288 320 = true := by native_decide
#print axioms block9
end Q6
