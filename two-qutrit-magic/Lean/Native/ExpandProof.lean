import Base
open Finset
open R3.Magic R3.Magic.Certificate
namespace Q6
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
def elem (r : R) (f : ℕ → F → ℤ) := ∑ i, r.2 i * f r.1 i
def evalT (s : List R) (f : ℕ → F → ℤ) := (s.map fun r => elem r f).sum
@[simp] lemma ec (r : R) (s : List R) (f : ℕ → F → ℤ) :
    evalT (r::s) f = elem r f + evalT s f := by simp [evalT]
@[simp] lemma en (f : ℕ → F → ℤ) : evalT [] f = 0 := rfl
theorem eadd (r s : R) (h : r.1 = s.1) (f : ℕ → F → ℤ) :
    elem (add r s) f = elem r f + elem s f := by
  have ht (k : F3) : (add r s).2 k = r.2 k + s.2 k := by
    have u : ∀ i : F3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases u k with rfl|rfl|rfl <;> rfl
  have hp : (add r s).1 = r.1 := rfl
  simp only [elem,hp,ht,h,add_mul,sum_add_distrib]

theorem esq (s : List R) (f : ℕ → F → ℤ) : evalT (squash s) f = evalT s f := by
  induction s with
  | nil => rfl
  | cons a xs ih =>
    rw [squash,ec,← ih]
    cases squash xs with
    | nil => simp
    | cons r rs =>
      simp only
      split
      · rename_i h
        rw [ec,eadd _ _ h,ec,add_assoc]
      · rfl

theorem epush (x : QP) (r : R) (j : F) (f : ℕ → F → ℤ) :
    elem (push x r j) f = elem r (fun k i => f (weight (x.1,j)+k) (x.2*j+i)) := by
  have ht (k : F) : (push x r j).2 k = r.2 (k - x.2*j) := by
    have u : ∀ i : F, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases u k with rfl|rfl|rfl <;> rfl
  have hp : (push x r j).1 = weight (x.1,j)+r.1 := rfl
  unfold elem
  symm
  apply Fintype.sum_equiv (Equiv.addLeft (x.2*j))
  intro k
  simp only [hp,ht,Equiv.coe_addLeft,add_sub_cancel_left]

theorem espread (x : QP) (s : List R) (f : ℕ → F → ℤ) :
    evalT (spread x s) f =
    ∑ j : F, evalT s (fun k i => f (weight (x.1,j)+k) (x.2*j+i)) := by
  induction s with
  | nil => simp [spread]
  | cons r s ih =>
    have e : spread x (r::s) =
      push x r 0 :: push x r 1 :: push x r 2 :: spread x s := rfl
    simp only [e,ec,epush,ih,sum_add_distrib]
    simp only [show ∀ g : F → ℤ, ∑ i, g i = g 0 + g 1 + g 2 from Fin.sum_univ_three]
    abel

theorem eexpand {n : ℕ} (w : Word n) (f : ℕ → F → ℤ) :
    evalT (expand w) f = Sparse.act (Sparse.expand w) (fun m i => f (code m) i) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [expand,esq]
    have h (u : List R) :
        evalT (u.mergeSort (fun r s => r.1 ≤ s.1)) f = evalT u f :=
      ((List.mergeSort_perm u (fun r s => r.1 ≤ s.1)).map _).sum_eq
    rw [h,espread,Sparse.expand,Sparse.act_grow]
    apply sum_congr rfl
    intro j _
    rw [ih]
    simp only [inc]

def integralRow (s t : List R) (g : ℕ → ℕ → ℤ) :=
  (s.map fun r => (t.map fun u => cf r.2 u.2 * g r.1 u.1).sum).sum

theorem ce (a b : F3 → ℤ) : cf a b = Sparse.coeff a b := by
  unfold cf Sparse.coeff
  simp only [show ∀ h : F → ℤ, ∑ i, h i = h 0 + h 1 + h 2 from Fin.sum_univ_three]

theorem row_eq (s t : List R) (g : ℕ → ℕ → ℤ) :
    integralRow s t g = evalT s (fun m i => evalT t (fun n j =>
      ((if i = j then 3 else 0) - 1) * g m n)) := by
  unfold integralRow evalT
  congr 1
  apply List.map_congr_left
  intro c _
  unfold elem
  induction t with
  | nil => simp
  | cons e t ih =>
    simp only [List.map_cons,List.sum_cons,ih,mul_add,sum_add_distrib]
    congr 1
    rw [ce,Sparse.coeff_eq]
    simp only [sum_mul,mul_sum,mul_assoc]
    rfl

theorem trimSum (s : List R) (g : R → ℤ)
    (hz : ∀ r, r.2 0 = r.2 1 → r.2 0 = r.2 2 → g r = 0) :
    ((trim s).map g).sum = (s.map g).sum := by
  induction s with
  | nil => rfl
  | cons r t ih =>
    unfold trim at *
    rw [List.filter_cons]
    split_ifs with h
    · simp only [List.map_cons,List.sum_cons,ih]
    · simp at h
      simp only [List.map_cons,List.sum_cons,hz r h.1 h.2,zero_add,ih]

theorem rowTrim (s t : List R) (g : ℕ → ℕ → ℤ) :
    integralRow (trim s) (trim t) g = integralRow s t g := by
  unfold integralRow
  rw [trimSum s]
  · congr 1
    apply List.map_congr_left
    intro c _
    apply trimSum
    exact fun r h k => by rw [ce,Sparse.const_right _ _ h k,zero_mul]
  · intro c h k
    simp only [ce,Sparse.const_left _ _ h k,zero_mul,List.sum_map_zero]
end Q6
