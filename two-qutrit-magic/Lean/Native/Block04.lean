import CData
set_option maxHeartbeats 0
set_option maxRecDepth 5000
namespace Q6
theorem block4 : part tri src tgt 128 160 = true := by native_decide
#print axioms block4
end Q6
