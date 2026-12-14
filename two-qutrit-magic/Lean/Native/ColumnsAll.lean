import ColProof
import Block00
import Block01
import Block02
import Block03
import Block04
import Block05
import Block06
import Block07
import Block08
import Block09
import Block10
import Block11
namespace Q6
set_option maxHeartbeats 1400000
set_option maxRecDepth 1500
theorem allColumns : ∀ j : J, compareRow tri.toUTF8 (lines src) (lines tgt) j = true := by
  intro j
  by_cases h0 : j.val < 32
  · exact partEq _ _ _ _ _ block0 j (by omega) h0
  by_cases h1 : j.val < 64
  · exact partEq _ _ _ _ _ block1 j (by omega) h1
  by_cases h2 : j.val < 96
  · exact partEq _ _ _ _ _ block2 j (by omega) h2
  by_cases h3 : j.val < 128
  · exact partEq _ _ _ _ _ block3 j (by omega) h3
  by_cases h4 : j.val < 160
  · exact partEq _ _ _ _ _ block4 j (by omega) h4
  by_cases h5 : j.val < 192
  · exact partEq _ _ _ _ _ block5 j (by omega) h5
  by_cases h6 : j.val < 224
  · exact partEq _ _ _ _ _ block6 j (by omega) h6
  by_cases h7 : j.val < 256
  · exact partEq _ _ _ _ _ block7 j (by omega) h7
  by_cases h8 : j.val < 288
  · exact partEq _ _ _ _ _ block8 j (by omega) h8
  by_cases h9 : j.val < 320
  · exact partEq _ _ _ _ _ block9 j (by omega) h9
  by_cases h10 : j.val < 352
  · exact partEq _ _ _ _ _ block10 j (by omega) h10
  exact partEq _ _ _ _ _ block11 j (by omega) j.isLt
#print axioms allColumns
end Q6

