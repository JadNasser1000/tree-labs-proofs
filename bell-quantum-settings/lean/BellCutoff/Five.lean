module
public import BellCutoff.Data
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace BellCutoff.Five

/-- Binary behaviors are determined by single-party marginals and joint (1,1)
probabilities. Coordinate 0 is the normalization coordinate. -/
abbrev Coord (n : Nat) := Fin (4+4*n)

def bit (a i : Nat) : Nat := (a.testBit i).toNat

def vertex (n : Nat) (a : Fin 8) (b : Fin (2^n)) (k : Coord n) : Nat :=
  if k = 0 then 1 else if k.val < 4 then bit a.val (k.val-1)
  else if k.val < 4+n then bit b.val (k.val-4)
  else bit a.val ((k.val-4-n)/n) * bit b.val ((k.val-4-n)%n)

/-- Finite convex combinations of deterministic local response functions,
allowing arbitrary real weights. -/
def Local (n : Nat) (p : Coord n → ℝ) : Prop :=
  ∃ (m : Nat) (a : Fin m → Fin 8) (b : Fin m → Fin (2^n)) (w : Fin m → ℝ),
    (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∀ k, p k = ∑ i, w i * vertex n (a i) (b i) k

def keep (d : Fin 5) (j : Nat) := if j < d.val then j else j+1

def restriction (d : Fin 5) (k : Coord 4) : Coord 5 :=
  if k.val < 4 then ⟨k.val, by omega⟩
  else if k.val < 8 then ⟨4+keep d (k.val-4), by unfold keep; split <;> omega⟩
  else ⟨9 + 5*((k.val-8)/4) + keep d ((k.val-8)%4), by
    have h := k.isLt
    change k.val < 20 at h
    unfold keep; split <;> omega⟩

noncomputable def behavior (k : Coord 5) : ℝ := (target k : ℝ)/1280

theorem deterministic_bound : ∀ (a : Fin 8) (b : Fin 32),
    ∑ k, coefficient k * (vertex 5 a b k : ℤ) ≤ 1 := by decide +kernel

theorem bound_of_local (p : Coord 5 → ℝ) (h : Local 5 p) :
    ∑ k, (coefficient k : ℝ)*p k ≤ 1 := by
  obtain ⟨m,a,b,w,hw,hs,hp⟩ := h
  calc
    _ = ∑ i, w i * (∑ k, (coefficient k : ℝ)*vertex 5 (a i) (b i) k) := by
      simp_rw [hp, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ ≤ ∑ i, w i * 1 := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hw i)
      exact_mod_cast deterministic_bound (a i) (b i)
    _ = 1 := by simpa using hs

theorem nonlocal : ¬ Local 5 behavior := by
  have h : ∑ k, coefficient k * (target k : ℤ) = 1284 := by decide +kernel
  have hr : ∑ k, (coefficient k : ℝ) * (target k : ℝ) = 1284 := by exact_mod_cast h
  intro hl
  have bad := bound_of_local behavior hl
  simp only [behavior, ← mul_div_assoc, ← Finset.sum_div, hr] at bad
  norm_num at bad

theorem deletion_local (d : Fin 5) : Local 4 (fun k => behavior (restriction d k)) := by
  have mass : ∀ j, ∑ i, (certificate j i).2.2 = 25600 := by decide +kernel
  have entry : ∀ j k, 20 * target (restriction j k) =
    ∑ i, (certificate j i).2.2 * vertex 4 (certificate j i).1 (certificate j i).2.1 k := by
    decide +kernel
  refine ⟨20, fun i => (certificate d i).1, fun i => (certificate d i).2.1,
    fun i => ((certificate d i).2.2 : ℝ) / 25600, fun _ => by positivity, ?_, ?_⟩
  · have h : (∑ i, ((certificate d i).2.2 : ℝ)) = 25600 := by exact_mod_cast mass d
    rw [← Finset.sum_div, h]; norm_num
  · intro k
    have h : 20 * (target (restriction d k) : ℝ) =
      ∑ i, ((certificate d i).2.2 : ℝ) * vertex 4 (certificate d i).1 (certificate d i).2.1 k := by
      exact_mod_cast entry d k
    simp only [behavior, div_mul_eq_mul_div, ← Finset.sum_div, ← h]
    ring

end BellCutoff.Five
