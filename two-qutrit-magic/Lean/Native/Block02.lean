import CData
set_option maxHeartbeats 0
set_option maxRecDepth 5000
namespace Q6
theorem block2 : part tri src tgt 64 96 = true := by native_decide
#print axioms block2
end Q6
