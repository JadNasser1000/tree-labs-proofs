import R3.Concrete
namespace R3.Magic.Certificate.R4
def ds : String := include_str "../Data/words.txt"
def ss : String := include_str "../Data/squares.txt"
def ws : String := include_str "../Check/weights"

/-- Fully specified Boolean. Its reduction to true is not claimed here. -/
def fullCheck : Bool := test ds ss ws

theorem implication : fullCheck = true → QutritClaim := checked ds ss ws
theorem min_implication : fullCheck = true →
    IsLeast {x : ℝ | ∃ z : State, energy z = 1 ∧ purity z = x} (17/81) :=
  minimum_checked ds ss ws

end R3.Magic.Certificate.R4
