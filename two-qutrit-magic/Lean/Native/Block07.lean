import CData
set_option maxHeartbeats 0
set_option maxRecDepth 5000
namespace Q6
theorem block7 : part tri src tgt 224 256 = true := by native_decide
#print axioms block7
end Q6
