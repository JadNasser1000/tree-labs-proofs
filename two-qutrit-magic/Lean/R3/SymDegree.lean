import R3.FourierCount

/-! Multiset compression by consecutive binomial expansion.
    Each step chooses the number of positions occupied by one more point.
    No word needs to be generated to evaluate a histogram. -/
open Finset
namespace R3.Magic.Certificate

namespace Degree
open Sparse

def raise (x : QP) (j : ℕ) (m : Counts) : Counts :=
  fun y => (if x = y then j else 0) + m y

lemma raise_zero (x : QP) : raise x 0 = id := by
  funext m y
  simp [raise]

lemma raise_succ (x : QP) (j : ℕ) (m : Counts) :
    raise x (j+1) m = incr (raise x j m) x := by
  funext y
  simp only [raise, incr]
  split <;> omega

lemma raise_comm (x y : QP) (j : ℕ) (m : Counts) :
    raise x j (incr m y) = incr (raise x j m) y := by
  funext z
  simp only [raise, incr, add_left_comm]

def fold : List QP → ℕ → (Counts → ℤ) → ℤ
  | [], k, g => if k = 0 then g (fun _ => 0) else 0
  | x::xs, k, g => ∑ j ∈ range (k+1), (k.choose j : ℤ) * fold xs (k-j) (fun m => g (raise x j m))

lemma fold_zero (xs : List QP) (g : Counts → ℤ) : fold xs 0 g = g (fun _ => 0) := by
  induction xs with
  | nil => simp [fold]
  | cons x xs ih => simp [fold, raise_zero, ih]

lemma pascal (n : ℕ) (g : ℕ → ℕ → ℤ) :
    (∑ j ∈ range (n+1+1), ((n+1).choose j : ℤ) * g j (n+1-j)) =
    (∑ j ∈ range (n+1), (n.choose j : ℤ) * g (j+1) (n-j)) +
    (∑ j ∈ range (n+1), (n.choose j : ℤ) * g j (n-j+1)) := by
  have ht : (∑ j ∈ range (n+1), (n.choose j : ℤ) * g j (n-j+1)) =
      (∑ j ∈ range (n+1+1), (n.choose j : ℤ) * g j (n+1-j)) := by
    rw [sum_range_succ _ (n+1), Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
      Nat.cast_zero, zero_mul, add_zero]
    apply sum_congr rfl
    intro j hj
    rw [Nat.succ_sub (Nat.le_of_lt_succ (mem_range.mp hj))]
  rw [ht, sum_range_succ', sum_range_succ' (fun j => (n.choose j : ℤ) * g j (n+1-j))]
  simp only [Nat.choose_succ_succ', Nat.cast_add, Nat.choose_zero_right,
    Nat.succ_sub_succ_eq_sub, add_mul, sum_add_distrib, add_assoc]

lemma collect (xs : List QP) (n : ℕ) (c : ℕ → ℤ) (g : QP → ℕ → ℤ) :
    (∑ j ∈ range n, c j * (xs.map (fun y => g y j)).sum) =
    (xs.map (fun y => ∑ j ∈ range n, c j * g y j)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib, ih]

lemma fold_succ (xs : List QP) (n : ℕ) (g : Counts → ℤ) :
    fold xs (n+1) g = (xs.map (fun y => fold xs n (fun m => g (incr m y)))).sum := by
  induction xs generalizing n g with
  | nil => simp [fold]
  | cons x xs ih =>
    rw [fold, pascal n (fun j k => fold xs k (fun m => g (raise x j m)))]
    simp only [List.map_cons, List.sum_cons, fold, raise_succ, ih, raise_comm]
    rw [collect]

def points : List QP := [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]

lemma points_sum (f : QP → ℤ) : (points.map f).sum = ∑ y, f y := by
  rw [Fintype.sum_prod_type]
  simp only [show ∀ h : F → ℤ, ∑ x, h x = h 0 + h 1 + h 2 from Fin.sum_univ_three,
    points,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,add_assoc]
end Degree

def degreeSum (k : ℕ) (g : (QP → ℕ) → ℤ) : ℤ := Degree.fold Degree.points k g

theorem degreeSum_eq (k : ℕ) (g : (QP → ℕ) → ℤ) :
    degreeSum k g = ∑ w : Word k, g (multiplicity w) := by
  unfold degreeSum
  induction k generalizing g with
  | zero => simp [Degree.fold_zero,Sparse.mult_zero]
  | succ k ih =>
    rw [Degree.fold_succ, Degree.points_sum]
    conv_rhs => rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => QP)),Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    rw [ih]
    apply sum_congr rfl
    intro w _
    rw [Sparse.mult_succ]
    simp only [Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]

end R3.Magic.Certificate
