import TimeChart
import Mathlib.Tactic.DeriveFintype

noncomputable section
namespace Treelabs.EvolutionProgram
abbrev Axis := Fin 3
inductive Slot where
  | metric (i j : Axis) | inv (i j : Axis) | second (i j : Axis)
  | spatial (a i j : Axis) | magnetic (i j : Axis) | electric (i : Axis)
  | volume | invVolume
  deriving DecidableEq, Fintype
abbrev Series := ℝ
inductive Expr where
  | known (f : Series)
  | var (s : Slot)
  | add (u v : Expr)
  | neg (u : Expr)
  | mul (u v : Expr)
  | dx (i : Axis) (u : Expr)

namespace Expr
instance : Add Expr := ⟨add⟩
instance : Neg Expr := ⟨neg⟩
instance : Mul Expr := ⟨mul⟩
instance : Sub Expr := ⟨fun a b => a + -b⟩
def num (c : ℝ) : Expr := .known c
end Expr
end Treelabs.EvolutionProgram
