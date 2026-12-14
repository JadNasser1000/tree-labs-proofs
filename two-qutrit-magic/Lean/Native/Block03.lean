import CData
set_option maxHeartbeats 0
set_option maxRecDepth 5000
namespace Q6
theorem block3 : part tri src tgt 96 128 = true := by native_decide
#print axioms block3
end Q6
