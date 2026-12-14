import CData
set_option maxHeartbeats 0
set_option maxRecDepth 5000
namespace Q6
theorem block1 : part tri src tgt 32 64 = true := by native_decide
#print axioms block1
end Q6
