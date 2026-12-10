module
public import BellCutoff.Five
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section
namespace BellCutoff.Five
abbrev Mat := Matrix (Fin 2) (Fin 2) ℚ

/-- Real symmetric idempotents over the rational subfield of ℝ give projective
qubit effects. The other outcome uses the orthogonal complement. -/
def Projector (m : Mat) := m.transpose = m ∧ m*m = m
instance (m : Mat) : Decidable (Projector m) := inferInstanceAs (Decidable (_ ∧ _))

def diagonal (u v : ℚ) : Mat := ![![u,0], ![0,v]]
def tilted (z x : ℚ) : Mat := ![![(1+z)/2,x/2], ![x/2,(1-z)/2]]

/-- Born pairing on the real Bell state (|00⟩+|11⟩)/√2. The trace
formula is written for arbitrary real matrices using the transpose. -/
def born (a b : Mat) : ℚ := (a.transpose * b).trace/2

theorem born_entries (a b : Mat) :
    born a b = (a 0 0*b 0 0 + a 0 1*b 0 1 + a 1 0*b 1 0 + a 1 1*b 1 1)/2 := by
  simp [born, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ]; ring

def alice : Fin 3 → Mat := ![diagonal 0 1, tilted 0 (-1), 0]
def bob : Fin 5 → Mat := ![0, 1, tilted (3/5) (-4/5), tilted (3/5) (4/5), 0]

theorem effects : (∀ i, Projector (alice i)) ∧ (∀ j, Projector (bob j)) := by
  decide +kernel

def qubit (a : Fin 3 → Mat) (b : Fin 5 → Mat) (k : Coord 5) : ℚ :=
  if k = 0 then 1 else if k.val < 4 then born (a (Fin.ofNat 3 (k.val-1))) 1
  else if k.val < 9 then born 1 (b (Fin.ofNat 5 (k.val-4)))
  else born (a (Fin.ofNat 3 ((k.val-9)/5))) (b (Fin.ofNat 5 ((k.val-9)%5)))

/-- Rational finite shared-randomness mixtures of Bell-state qubit strategies;
equivalently, use a shared orthogonal block label on both systems. -/
def FlaggedQubit (p : Coord 5 → ℝ) : Prop :=
  ∃ (m : Nat) (weights : Fin m → ℚ) (a : Fin m → Fin 3 → Mat) (b : Fin m → Fin 5 → Mat),
    (∀ h, 0 ≤ weights h) ∧ (∑ h, weights h) = 1 ∧
    (∀ h i, Projector (a h i)) ∧ (∀ h j, Projector (b h j)) ∧
    ∀ k, p k = ((∑ h, weights h * qubit (a h) (b h) k : ℚ) : ℝ)

def classicalEffect (mask k : Nat) : Mat := if mask.testBit k then 1 else 0

def flagA : Fin 41 → Fin 3 → Mat :=
  Fin.cases alice (fun t i => classicalEffect (hidden t).1.val i)
def flagB : Fin 41 → Fin 5 → Mat :=
  Fin.cases bob (fun t j => classicalEffect (hidden t).2.val j)
def weights : Fin 41 → ℚ := Fin.cases (1/64) (fun _ => 63/(64*40))

theorem quantum : FlaggedQubit behavior := by
  refine ⟨41, weights, flagA, flagB, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  have h : ∀ k, (target k : ℚ)/1280 = ∑ t, weights t * qubit (flagA t) (flagB t) k := by
    decide +kernel
  intro k
  unfold behavior
  rw [← h k]
  push_cast
  rfl

theorem five_setting_cutoff :
    ∃ p : Coord 5 → ℝ, FlaggedQubit p ∧ ¬ Local 5 p ∧
      ∀ d : Fin 5, Local 4 (fun k => p (restriction d k)) :=
  ⟨behavior, quantum, nonlocal, deletion_local⟩

end BellCutoff.Five
