import CData
set_option maxHeartbeats 0
set_option maxRecDepth 5000
namespace Q6
theorem block10 : part tri src tgt 320 352 = true := by native_decide
#print axioms block10
end Q6
