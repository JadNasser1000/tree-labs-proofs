import CData
set_option maxHeartbeats 0
set_option maxRecDepth 5000
namespace Q6
theorem block6 : part tri src tgt 192 224 = true := by native_decide
#print axioms block6
end Q6
