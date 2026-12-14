import CData
set_option maxHeartbeats 0
set_option maxRecDepth 5000
namespace Q6
theorem block0 : part tri src tgt 0 32 = true := by native_decide
#print axioms block0
end Q6
