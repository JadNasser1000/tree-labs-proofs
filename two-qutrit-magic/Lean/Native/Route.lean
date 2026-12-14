import Source
import CData
namespace Q6
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem routeOk : checkRoutes ds tri (ys.map Prod.fst) = true := by native_decide
#print axioms routeOk
end Q6

