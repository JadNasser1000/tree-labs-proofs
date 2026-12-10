module
public import BellCutoff.Deletion
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Homogeneous coordinates for an arbitrary finite binary-Bob Bell scenario.
Alice's distinguished outcome is none. A deterministic behavior is the
outer product of the single-party indicator vectors. -/
@[expose] public section
namespace BellCutoff.Coordinates
variable {I A Y : Type*} [DecidableEq I] [DecidableEq A] [DecidableEq Y]
abbrev Axis (I A : Type*) := Option (I × A)
abbrev Space (I A Y : Type*) := (Option Y × Axis I A) → ℝ

def alice (s : I → Option A) : Axis I A → ℝ
  | none => 1
  | some (i,a) => if s i=some a then 1 else 0

def bob (b : Y → Bool) : Option Y → ℝ
  | none => 1
  | some y => if b y then 1 else 0

def vertex (s : I → Option A) (b : Y → Bool) : Space I A Y :=
  fun c => bob b c.1 * alice s c.2

def atomic (k : Option Y × Axis I A) : Space I A Y := fun c => if c=k then 1 else 0

noncomputable def weight (F : Space I A Y →ₗ[ℝ] ℝ) (k : Option Y × Axis I A) := F (atomic k)

theorem linear_evaluation [Fintype I] [Fintype A] [Fintype Y]
    (F : Space I A Y →ₗ[ℝ] ℝ) (p : Space I A Y) :
    F p = ∑ k, p k * weight F k := by
  classical
  have h : (∑ k, p k • atomic k) = p := by
    funext c
    simp [Finset.sum_apply, atomic, mul_ite]
  calc
    F p = F (∑ k, p k • atomic k) := congrArg F h.symm
    _ = _ := by simp [map_sum, weight]

/-- If a linear functional vanishes on all points in a finite family, it
can distinguish a point from their span precisely when that point is outside. -/
theorem in_span_of_tests {U V : Type*} [AddCommGroup U] [Module ℝ U]
    (d : V → U) (x : U) (all : ∀ F : U →ₗ[ℝ] ℝ, (∀ v, F (d v) = 0) → F x = 0) :
    x ∈ Submodule.span ℝ (Set.range d) := by
  by_contra h
  obtain ⟨F,hx,hker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  apply hx
  apply all F
  intro v
  have hmem : F (d v) ∈ (Submodule.span ℝ (Set.range d)).map F :=
    ⟨_,Submodule.subset_span ⟨v,rfl⟩,rfl⟩
  simpa [hker] using hmem

/-- Four explicit finite differences of deterministic strategies extract every
joint coordinate. The corresponding one-party and constant coordinates need
only two strategies and one strategy, respectively. -/
theorem deterministic_span [Fintype I] [Fintype A] [Fintype Y]
    (p : Space I A Y) : p ∈ Submodule.span ℝ
      (Set.range fun z : (I → Option A) × (Y → Bool) => vertex z.1 z.2) := by
  classical
  apply in_span_of_tests
  intro F hz
  let a0 : I → Option A := fun _ => none
  let b0 : Y → Bool := fun _ => false
  let a1 (i : I) (a : A) := Function.update a0 i (some a)
  let b1 (y : Y) := Function.update b0 y true
  have h0 : vertex a0 b0 = atomic (none,none) := by
    funext ⟨y,x⟩
    cases y <;> rcases x with _|⟨i,a⟩ <;> simp [vertex,alice,bob,atomic,a0,b0]
  have ha (i : I) (a : A) : vertex (a1 i a) b0 - vertex a0 b0 = atomic (none,some (i,a)) := by
    funext ⟨y,x⟩
    cases y <;> rcases x with _|⟨j,b⟩ <;>
      simp [vertex,alice,bob,atomic,a0,b0,a1,Function.update_apply]
    grind
  have hb (y : Y) : vertex a0 (b1 y) - vertex a0 b0 = atomic (some y,none) := by
    funext ⟨z,x⟩
    cases z <;> rcases x with _|⟨i,a⟩ <;>
      simp [vertex,alice,bob,atomic,a0,b0,b1,Function.update_apply]
  have hab (y : Y) (i : I) (a : A) :
      vertex (a1 i a) (b1 y) - vertex (a1 i a) b0 - vertex a0 (b1 y) + vertex a0 b0 =
        atomic (some y,some (i,a)) := by
    funext ⟨z,x⟩
    cases z <;> rcases x with _|⟨j,b⟩ <;>
      simp [vertex,alice,bob,atomic,a0,b0,a1,b1,Function.update_apply]
    grind
  have vanish (s : I → Option A) (b : Y → Bool) : F (vertex s b) = 0 := hz (s,b)
  have hw (k) : weight F k = 0 := by
    rcases k with ⟨y,x⟩
    unfold weight
    rcases y with _|y <;> rcases x with _|⟨i,a⟩
    · rw [← h0,vanish]
    · rw [← ha]; simp [vanish]
    · rw [← hb]; simp [vanish]
    · rw [← hab]; simp [vanish]
  rw [linear_evaluation F p]
  simp [hw]

end BellCutoff.Coordinates
