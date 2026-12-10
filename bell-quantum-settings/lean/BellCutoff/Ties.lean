module
public import BellCutoff.Cylinder
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section
namespace BellCutoff

def additiveValue {I A : Type*} [Fintype I] (v : I → A → ℝ) (s : I → A) :=
  ∑ j, v j (s j)

theorem change_one {I A : Type*} [Fintype I] (v : I → A → ℝ) (s t : I → A) (i : I)
    (same : ∀ j, j ≠ i → s j = t j) :
    additiveValue v s - additiveValue v t = v i (s i) - v i (t i) := by
  classical
  have hs := Finset.sum_erase_add (Finset.univ : Finset I) (fun j => v j (s j)) (Finset.mem_univ i)
  have ht := Finset.sum_erase_add (Finset.univ : Finset I) (fun j => v j (t j)) (Finset.mem_univ i)
  have h : ∑ j ∈ Finset.univ.erase i, v j (s j) = ∑ j ∈ Finset.univ.erase i, v j (t j) :=
    Finset.sum_congr rfl fun j hj => congrArg (v j) (same j (Finset.mem_erase.mp hj).1)
  unfold additiveValue
  linarith

/-- A function additive in the Alice outputs and constant on every distinguished
line is constant everywhere. This forces the singleton and line multipliers
in the large-X facet proof to coincide. -/
theorem lines_force_constant {n a : Nat} (v : Partition.X n → Partition.A a → ℝ)
    (h : ∀ i u w, additiveValue v (Partition.line i u) = additiveValue v (Partition.line i w))
    (s t : Partition.X n → Partition.A a) : additiveValue v s = additiveValue v t := by
  apply Finset.sum_congr rfl
  intro i _
  have eq := change_one v (Partition.line i (s i)) (Partition.line i (t i)) i
    (fun j hj => by simp [Partition.line,hj])
  rw [h i (s i) (t i), sub_self] at eq
  simpa [Partition.line] using (sub_eq_zero.mp (by simpa using eq.symm) :
    v i (Partition.line i (s i) i) = v i (Partition.line i (t i) i))

/-- A tie is a string with exactly one mismatch among the coordinates fixed by
a cylinder. Arbitrary values on the free coordinates are allowed. -/
def Tie {I A : Type*} (J : Finset I) (base s : I → A) : Prop :=
  ∃ i ∈ J, s i ≠ base i ∧ ∀ j ∈ J, j ≠ i → s j = base j

theorem tie_rigidity {I A : Type*} [Fintype I] [DecidableEq I] [DecidableEq A] [Nontrivial A]
    (J : Finset I) (hj : J.Nonempty) (base : I → A) (v : I → A → ℝ) (z : ℝ)
    (norm : ∀ i, v i (base i) = 0)
    (ties : ∀ s, Tie J base s → z + additiveValue v s = 0) (s : I → A) :
    z + additiveValue v s = z * (1 - ∑ i ∈ J, if s i = base i then (0 : ℝ) else 1) := by
  classical
  have baseZero : additiveValue v base = 0 := Finset.sum_eq_zero fun i _ => norm i
  have single (i : I) (hi : i ∈ J) (u : A) (hu : u ≠ base i) :
      v i u = -z := by
    let t := Function.update base i u
    have ht : Tie J base t := ⟨i,hi,by simpa [t] using hu,
      fun j _ hji => Function.update_of_ne hji _ _⟩
    have hdiff := change_one v t base i (fun j hji => Function.update_of_ne hji _ _)
    simp [t,baseZero,norm] at hdiff
    have hv := ties t ht
    dsimp [t] at hv
    linarith
  have free (i : I) (hi : i ∉ J) (u : A) : v i u = 0 := by
    obtain ⟨k,hk⟩ := hj
    obtain ⟨a,ha⟩ := exists_ne (base k)
    have hki : k ≠ i := fun eq => hi (eq ▸ hk)
    let t := Function.update base k a
    let d := Function.update t i u
    have ht : Tie J base t := ⟨k,hk,by simpa [t] using ha,
      fun j _ hjk => Function.update_of_ne hjk _ _⟩
    have hd : Tie J base d := by
      refine ⟨k,hk,by simpa [d,t,hki] using ha,?_⟩
      intro j hj' h
      have hji : j ≠ i := fun eq => hi (eq ▸ hj')
      simp [d,t,hji,h]
    have he := change_one v d t i (fun j hji => Function.update_of_ne hji _ _)
    have hdv := ties d hd
    have htv := ties t ht
    have hti : v i (t i) = 0 := by simp [t,Ne.symm hki,norm]
    have hdi : d i = u := Function.update_self _ _ _
    rw [hti,hdi] at he
    linarith
  have hs : additiveValue v s = ∑ i ∈ J, v i (s i) := by
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => free i hi _
  rw [hs, mul_sub, mul_one, Finset.mul_sum]
  have hval : (∑ i ∈ J, v i (s i)) = -∑ i ∈ J, z * (if s i = base i then (0:ℝ) else 1) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : s i = base i
    · simp [h,norm]
    · simp [h,single i hi _ h]
  linarith

end BellCutoff
