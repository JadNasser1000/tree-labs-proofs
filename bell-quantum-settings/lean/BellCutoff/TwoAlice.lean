module
public import BellCutoff.Qubit
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section
namespace BellCutoff.TwoAlice
open Five

/-- Label zero here means the first nonzero outcome of the original
experiment. There are a+1 such labels when Alice has a+2 outcomes. -/
abbrev NonzeroLabel (a : Nat) := Fin (a+1)
abbrev Setting (a : Nat) := Option (NonzeroLabel a × NonzeroLabel a)

theorem setting_count (a : Nat) : Fintype.card (Setting a) = (a+2)^2 - 2*(a+1) := by
  simp [Setting,NonzeroLabel]
  have h : (a+2)^2 = (a+1)*(a+1) + 1 + 2*(a+1) := by ring
  omega

def r : Mat := diagonal 1 0
def c : Mat := tilted 0 1
def row {a} (i : NonzeroLabel a) : Mat := if i=0 then r else 0
def col {a} (j : NonzeroLabel a) : Mat := if j=0 then c else 0
def bob {a} : Setting a → Mat
  | none => 1 - tilted (3/5) (4/5)
  | some (i,j) => if i=0 then (if j=0 then tilted (3/5) (-4/5) else 1) else 0

theorem projective (a : Nat) : (∀ i : NonzeroLabel a, Projector (row i) ∧ Projector (col i)) ∧
    ∀ j : Setting a, Projector (bob j) := by
  constructor
  · intro i
    by_cases h : i=0 <;> simp only [row,col,h,↓reduceIte] <;> decide +kernel
  · rintro (_|⟨i,j⟩)
    · exact (by decide +kernel : Projector ((1:Mat) - tilted (3/5) (4/5)))
    · by_cases hi : i=0 <;> by_cases hj : j=0 <;>
        simp only [bob, hi, hj, ↓reduceIte] <;> decide +kernel

def term {a} (i j : NonzeroLabel a) := born (col j - row i) (bob (some (i,j)))

theorem row_value {a} (i j : NonzeroLabel a) : term i j =
    if i=0 then (if j=0 then -(7/20:ℚ) else -1/2) else 0 := by
  by_cases hi : i=0 <;> by_cases hj : j=0 <;>
    simp only [term, col, row, bob, hi, hj, ↓reduceIte] <;> decide +kernel

/-- The original two-input functional, retaining all (a+1)^2 pair settings
and the additional star setting. Bob's outcome 1 is the displayed projector. -/
def score (a : Nat) : ℚ :=
  1 + (a:ℚ)*born r 1 - born c 1 +
    (∑ i : NonzeroLabel a, ∑ j : NonzeroLabel a, term i j) +
    born (r+c-1) (bob (a := a) none)

theorem raw_violation (a : Nat) : score a = -1/5 := by
  have rows : ∀ i : NonzeroLabel a, (∑ j : NonzeroLabel a, term i j) =
      if i=0 then -(7/20:ℚ) + a*(-1/2) else 0 := by
    intro i
    by_cases hi : i=0
    · subst i
      rw [Fin.sum_univ_succ]
      simp [row_value,NonzeroLabel]
    · simp [row_value,hi]
  unfold score
  simp_rw [rows]
  rw [show born r 1 = 1/2 by decide +kernel, show born c 1 = 1/2 by decide +kernel,
    show born (r+c-1) (bob (a := a) none) = -(7/20) from
      (by decide +kernel : born (r+c-1) ((1:Mat)-tilted (3/5) (4/5)) = -(7/20))]
  simp
  ring

end BellCutoff.TwoAlice
