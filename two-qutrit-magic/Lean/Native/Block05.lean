import CData
set_option maxHeartbeats 0
set_option maxRecDepth 5000
namespace Q6
theorem block5 : part tri src tgt 160 192 = true := by native_decide
#print axioms block5
end Q6
