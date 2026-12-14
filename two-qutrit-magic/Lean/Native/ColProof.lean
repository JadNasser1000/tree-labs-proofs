import Base
open Finset
open R3.Magic R3.Magic.Certificate
namespace Q6
set_option maxHeartbeats 450000
set_option maxRecDepth 1400
def squares (ds : ByteArray) (s : String) : Squares 8487 378 where
  lhs := lhs ds
  rhs := rhs ds
  coeff := source s

theorem atFn {α : Type} {n : ℕ} (f : Fin n → α) (i : Fin n) (z : α) :
    (Array.ofFn f)[i.val]?.getD z = f i := by
  rw [Array.getD_getElem?,dif_pos (by simp),Array.getElem_ofFn]

theorem crossEq (ds tr : ByteArray) (d : Table) (ht : checkTri ds tr d = true)
    (a b : B) (h : b.val ≤ a.val) (s : String) :
    triangle tr a b = Compute.loc ((squares ds s).cross (routes ds d) a b) := by
  have test := (Compute.allFin_iff _).mp ((Compute.allFin_iff _).mp ht a) ⟨b.val,Nat.lt_succ_of_le h⟩
  simp only [atFn,beq_iff_eq] at test
  simp only [Compute.loc,Squares.cross,squares,routes,plus,encoded]
  exact test

theorem triangleAgg {d l : ℕ} (t u : Fin d → Fin d → ℕ) (f : Fin d → ℤ)
    (h : ∀ a b, b.val ≤ a.val → t a b = u a b) (i : Fin l) :
    (Compute.aggregate l t f)[i.val]?.getD 0 = (Compute.aggregate l u f)[i.val]?.getD 0 := by
  rw [Compute.aggregate_eq,Compute.aggregate_eq]
  apply sum_congr rfl
  intro a _
  unfold Compute.rawRow
  simp only [h a a le_rfl]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [h _ _ (Nat.le_of_lt j.isLt)]

theorem partEq (t s c : String) (lo hi : ℕ) (h : part t s c lo hi = true)
    (j : J) (a : lo ≤ j.val) (b : j.val < hi) :
    compareRow t.toUTF8 (lines s) (lines c) j = true := by
  change Compute.allFin (fun i : J => if lo ≤ i.val ∧ i.val < hi then
    compareRow t.toUTF8 (lines s) (lines c) i else true) = true at h
  simpa only [if_pos (And.intro a b)] using (Compute.allFin_iff _).mp h j

theorem columns_eq (ds : ByteArray) (t s c : String) (d : Table)
    (ht : checkTri ds t.toUTF8 d = true)
    (hc : ∀ j : J, compareRow t.toUTF8 (lines s) (lines c) j = true) :
    columns c = (squares ds s).columns (routes ds d) := by
  funext j i
  have e := hc j
  change (Compute.aggregate 10328 (triangle t.toUTF8) (source s j) ==
    entry (lines c) j) = true at e
  have e' := eq_of_beq e
  simp only [columns, atFn]
  rw [← e', triangleAgg _ _ _ (fun a b h => crossEq ds t.toUTF8 d ht a b h s) i]
  have hsym (a b : B) : (squares ds s).cross (routes ds d) a b =
      (squares ds s).cross (routes ds d) b a := by
    unfold Squares.cross
    rw [symmTag,add_comm (Certificate.multiplicity ((squares ds s).rhs a)),
       add_comm (Certificate.multiplicity ((squares ds s).lhs a))]
  rw [Compute.aggregate_column _ _ hsym, Squares.columns_eq]
  rfl
end Q6
