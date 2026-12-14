import CData
set_option maxHeartbeats 0
set_option maxRecDepth 5000
namespace Q6
theorem block8 : part tri src tgt 256 288 = true := by native_decide
#print axioms block8
end Q6
