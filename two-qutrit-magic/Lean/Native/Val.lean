import Source
import CData
namespace Q6
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem valOk : verify ds tgt ws qs xs ys = true := by native_decide
#print axioms valOk
end Q6

