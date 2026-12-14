import Base
namespace Q6
open R3.Magic.Certificate
set_option maxHeartbeats 0
set_option maxRecDepth 5000
theorem aff : ∀ g : Fin 729, affineTest (image g) = true := by native_decide
#print axioms aff
theorem quadOk : quadList = qs := by native_decide
#print axioms quadOk
theorem sixOk : codeList 6 = xs := by native_decide
#print axioms sixOk
theorem tenOk : codeList 10 = ys := by native_decide
#print axioms tenOk
theorem colorOk : classes = true := by native_decide
#print axioms colorOk
end Q6
