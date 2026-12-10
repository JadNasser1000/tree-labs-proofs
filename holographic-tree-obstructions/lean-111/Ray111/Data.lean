module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.Tauto
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.NormNum

/-!
# The data: labels, the He–Hubeny–Rota vector `S111`, and the five-party ray

Seven labels: the six parties `A, …, F` and the purifier `O`.
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Ray111

/-- The seven boundary labels; `O` is the purifier. -/
inductive Label
  | A | B | C | D | E | F | O
  deriving DecidableEq, Repr

open Label

instance : Fintype Label :=
  ⟨{A, B, C, D, E, F, O}, fun x => by cases x <;> decide⟩

/-- `A` and `B` have mass `1`; `C, D, E, F, O` have mass `2`. -/
def mass : Label → ℕ
  | A => 1
  | B => 1
  | _ => 2

/-- Total mass of a label set. -/
def totalMass (I : Finset Label) : ℕ := ∑ l ∈ I, mass l

/-- The four exceptional heavy triples `CDE, CDF, EFO, DFO`. -/
def exceptional : Finset (Finset Label) := {{C, D, E}, {C, D, F}, {E, F, O}, {D, F, O}}

/-- The target vector, with natural-number values: `min(d(I), 12 - d(I))`, except that the
four bipartitions represented by the exceptional triples have value `4`. -/
def S111N (I : Finset Label) : ℕ :=
  if I ∈ exceptional ∨ Iᶜ ∈ exceptional then 4 else min (totalMass I) (12 - totalMass I)

/-- The He–Hubeny–Rota six-party entropy vector #111, as a function on all label sets
(including the purifier `O`). -/
def S111 (I : Finset Label) : ℝ := (S111N I : ℝ)

/-- The five heavy labels. -/
def heavy : Finset Label := {C, D, E, F, O}

/-- Bit position of a heavy label in a mask. -/
def idx : Label → ℕ
  | C => 0
  | D => 1
  | E => 2
  | F => 3
  | O => 4
  | _ => 0

/-- The set of heavy labels encoded by the mask `m` (`C = 1, D = 2, E = 4, F = 8, O = 16`). -/
def sub (m : ℕ) : Finset Label := heavy.filter fun l => m.testBit (idx l)

/-- The five-party ray `v` (with `X = A ∪ B` as exterior label), indexed by masks. -/
def rayN : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 2
  | 8 => 1 | 9 => 2 | 10 => 2 | 11 => 2 | 12 => 2 | 13 => 3 | 14 => 3 | 15 => 2
  | 16 => 1 | 17 => 2 | 18 => 2 | 19 => 3 | 20 => 2 | 21 => 3 | 22 => 3 | 23 => 2
  | 24 => 2 | 25 => 3 | 26 => 2 | 27 => 2 | 28 => 2 | 29 => 2 | 30 => 2 | 31 => 1
  | _ => 0

/-- The five-party ray with real values. -/
def ray (m : ℕ) : ℝ := (rayN m : ℝ)

theorem mem_sub {l : Label} {m : ℕ} : l ∈ sub m ↔ l ∈ heavy ∧ m.testBit (idx l) = true := by
  simp [sub]

theorem sub_subset (m : ℕ) : sub m ⊆ heavy := Finset.filter_subset _ _

theorem A_notMem_sub (m : ℕ) : A ∉ sub m := fun h => by
  have := (mem_sub.1 h).1; revert this; decide

theorem B_notMem_sub (m : ℕ) : B ∉ sub m := fun h => by
  have := (mem_sub.1 h).1; revert this; decide

theorem sub_union (a b : ℕ) : sub a ∪ sub b = sub (a ||| b) := by
  ext l
  simp only [Finset.mem_union, mem_sub, Nat.testBit_or, Bool.or_eq_true]
  tauto

theorem sub_disjoint {a b : ℕ} (h : a &&& b = 0) : Disjoint (sub a) (sub b) := by
  rw [Finset.disjoint_left]
  intro l ha hb
  have := Nat.testBit_and a b (idx l)
  rw [h, (mem_sub.1 ha).2, (mem_sub.1 hb).2] at this
  simp at this

theorem sub_zero : sub 0 = ∅ := by decide

theorem sub_compl : ∀ m < 32, sub 31 \ sub m = sub (31 - m) := by decide

/-- On heavy sets, `S111` is twice the ray. -/
theorem S111N_sub : ∀ m < 32, S111N (sub m) = 2 * rayN m := by decide

theorem S111N_A : S111N {A} = 1 := by decide
theorem S111N_B : S111N {B} = 1 := by decide
theorem S111N_AB : S111N {A, B} = 2 := by decide

/-- For heavy singletons, pairs and the exceptional triples `Y` (exactly the heavy sets whose
ray value does not exceed that of their heavy complement), `S(YA) = S(Y) + S(A)`. -/
theorem S111N_insert_A : ∀ m < 32, rayN m ≤ rayN (31 - m) →
    S111N (insert A (sub m)) = S111N (sub m) + 1 := by decide

theorem S111N_insert_B : ∀ m < 32, rayN m ≤ rayN (31 - m) →
    S111N (insert B (sub m)) = S111N (sub m) + 1 := by decide

/-- Every heavy label is a singleton mask with ray value `1`. -/
theorem heavy_single : ∀ l ∈ heavy, ∃ m < 32, sub m = {l} ∧ rayN m = 1 := by decide

end Ray111
