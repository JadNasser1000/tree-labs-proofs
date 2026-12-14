import R3.Compute
import R3.Inference
open Finset
namespace R3.Magic.Certificate.Compute
variable {n k : ℕ}

theorem total_eq (f : Fin n → ℤ) : total f = ∑ i, f i := by
  induction n with
  | zero => simp [total, Fin.foldl_zero]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, ← ih]
    exact Fin.foldl_succ_last (fun x i => x + f i) 0

theorem memo_eq (f : Fin n → ℤ) : memo f = f := by
  funext i
  simp only [memo, Array.getD_getElem?]
  rw [dif_pos (by simp)]
  rw [Array.getElem_ofFn]

theorem allFin_iff (p : Fin n → Bool) : allFin p = true ↔ ∀ i, p i = true := by
  induction n with
  | zero => simp [allFin]
  | succ n ih =>
    rw [allFin,Fin.foldl_succ_last,Bool.and_eq_true,Fin.forall_fin_succ']
    exact and_congr (ih (fun i => p i.castSucc)) Iff.rfl

theorem mv_eq (A : Fin n → Fin n → ℤ) (x : Fin n → ℤ) : mv A x = trans A x := by
  unfold mv
  funext j
  rw [total_eq]
  unfold trans
  apply sum_congr rfl
  intro i _
  by_cases h : A i j = 0 <;> simp [h]

theorem initial_eq (H I : Fin n → ℤ) (C : Fin k → Fin n → ℤ)
    (q : ℤ) (w : Fin k → ℤ) : initial H I C q w = residual H I C q w := by
  unfold initial
  funext i
  rw [total_eq]
  unfold residual
  congr 1
  apply sum_congr rfl
  intro j _
  by_cases h : C j i = 0 <;> simp [h]

theorem accept_iff (A : Fin n → Fin n → ℤ) (H I : Fin n → ℤ)
    (C : Fin k → Fin n → ℤ) (q : ℤ) (w : Fin k → ℤ) :
    accept A H I C q w = true ↔
    (0 < q ∧ ∀ j, 0 < w j) ∧ ∀ i, projected A (8 * 59049) (residual H I C q w) i = 0 := by
  change (decide (0 < q) && allFin (fun j => decide (0 < w j)) &&
    zeros (memo (initial H I C q w)) (memo (mv A (memo (initial H I C q w))))
      (memo (mv A (memo (mv A (memo (initial H I C q w))))))) = true ↔ _
  simp only [memo_eq,zeros, Bool.and_eq_true,allFin_iff,decide_eq_true_eq,beq_iff_eq,
    mv_eq,initial_eq,projected]
  norm_num

end R3.Magic.Certificate.Compute
