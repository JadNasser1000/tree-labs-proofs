module
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring

/-! Partitions of Alice response strings in the X ≥ 3 facet construction.
Using X=n+3, A=a+2 makes the lower bounds part of the types. -/
@[expose] public section
namespace BellCutoff.Partition
abbrev X (n : Nat) := Fin (n+3)
abbrev A (a : Nat) := Fin (a+2)

def pred {n} (i : X n) : X n := ⟨if i.val=0 then n+2 else i.val-1, by split <;> omega⟩

theorem pred_ne {n} (i : X n) : pred i ≠ i := by
  intro h
  have := congrArg Fin.val h
  simp only [pred] at this
  split at this <;> omega

theorem pred_inj {n} : Function.Injective (@pred n) := by
  intro i j h
  apply Fin.ext
  have := congrArg Fin.val h
  simp only [pred] at this
  split at this <;> split at this <;> omega

theorem pred_pred_ne {n} (i : X n) : pred (pred i) ≠ i := by
  intro h
  have := congrArg Fin.val h
  simp only [pred] at this
  split_ifs at this <;> omega

def line {n a : Nat} (i : X n) (v : A a) (j : X n) : A a :=
  if j = i then v else if j = pred i then 1 else 0

theorem lines_inj {n a : Nat} :
    Function.Injective (fun p : X n × A a => line p.1 p.2) := by
  rintro ⟨i,v⟩ ⟨j,w⟩ h
  have hi : i = j := by
    by_contra ij
    have pi : pred i ≠ pred j := fun he => ij (pred_inj he)
    have u := congrFun h (pred i)
    have v' := congrFun h (pred j)
    change line i v (pred i) = line j w (pred i) at u
    change line i v (pred j) = line j w (pred j) at v'
    have one : (1 : A a) ≠ 0 := by intro f; have := congrArg Fin.val f; simp at this
    have h1 : pred i = j := by
      by_contra neq
      simp [line,pred_ne,neq,pi,one] at u
    have h2 : pred j = i := by
      by_contra neq
      simp [line,pred_ne,neq,Ne.symm pi,one.symm] at v'
    exact pred_pred_ne i ((congrArg pred h1).trans h2)
  subst j
  have hval := congrFun h i
  have : v = w := by simpa [line] using hval
  simp [this]

def Cell (n a : Nat) := X n ⊕ {s : X n → A a // s ∉ Set.range (fun p : X n × A a => line p.1 p.2)}

instance (n a : Nat) : Finite (Cell n a) := inferInstanceAs (Finite (Sum _ _))

theorem cell_card (n a : Nat) : Nat.card (Cell n a) = (a+2)^(n+3) - (n+3)*(a+1) := by
  classical
  let f := fun p : X n × A a => line p.1 p.2
  have hcard : Fintype.card (Set.range f) = (n+3)*(a+2) := by
    rw [Fintype.card_congr (Equiv.ofInjective f lines_inj).symm]
    simp [X,A]
  have htotal := Fintype.card_subtype_compl (fun s => s ∈ Set.range f)
  change Nat.card (X n ⊕ {s // s ∉ Set.range f}) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, htotal, hcard]
  simp only [X,A,Fintype.card_fin,Fintype.card_fun]
  have le : (n+3)*(a+2) ≤ (a+2)^(n+3) := by
    simpa [X,A] using Fintype.card_le_of_injective f lines_inj
  have eq : (n+3)*(a+2) = (n+3)*(a+1) + (n+3) := by ring
  omega

end BellCutoff.Partition
