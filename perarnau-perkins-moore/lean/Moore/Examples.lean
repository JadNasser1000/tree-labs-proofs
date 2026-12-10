module
public import Moore.Geometry
@[expose] public section
namespace Moore
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem singer_moore : MooreTenSix singer where
  pointDegree := pointDegree_of_rows _ (by decide +kernel)
  lineDegree := lineDegree_of_columns _ (by decide +kernel)
  noSquare := noSquare_of_counts _ (by decide +kernel)
  sixCycle := ⟨(0, 0), (1, 0), (2, 0), (1, 0), (2, 0), (0, 10), by unfold Hexagon; decide +kernel⟩
  order := by simp

theorem hughes_moore : MooreTenSix hughes where
  pointDegree := pointDegree_of_rows _ (by decide +kernel)
  lineDegree := lineDegree_of_columns _ (by decide +kernel)
  noSquare := noSquare_of_counts _ (by decide +kernel)
  sixCycle := ⟨(0, 0), (0, 1), (0, 2), (0, 4), (0, 5), (1, 2), by unfold Hexagon; decide +kernel⟩
  order := by simp
end Moore
