import R3.Instance
import R3.Assembly

namespace R3.Magic.Certificate.R4
open Sparse

def assembled {l : ℕ} (r : Routes l) :=
  let a := Array.ofFn (fun i => build (rowItems r i))
  fun (i j : Fin l) => (a[i.val]?.getD #[])[j.val]?.getD 0

theorem assembled_eq {l : ℕ} (r : Routes l) :
    assembled r = matrixSliced label r.tag r.left r.right := by
  funext i j
  unfold assembled
  have h : (Array.ofFn (fun i => build (rowItems r i)))[i.val]?.getD #[] = build (rowItems r i) := by
    rw [Array.getD_getElem?,dif_pos (by simp),Array.getElem_ofFn]
  rw [h]
  exact rowItems_eq _ _ _

def vector (xs : List (Item 10328)) :=
  let a := build xs
  fun i : Fin 10328 => a[i.val]?.getD 0

theorem obj_eq (r : Routes 10328) : vector (objItems r) = r.objCoeff :=
  funext (objItems_eq r)
theorem norm_eq (r : Routes 10328) : vector (normItems r) = r.normCoeff :=
  funext (normItems_eq r)

def quickCore (r : Routes 10328) (s : Squares 8487 378) (w : ℤ × (Fin 378 → ℤ)) :=
  r.validRep && (errors r == 0) &&
    Compute.accept (assembled r) (vector (objItems r)) (vector (normItems r)) (tableCols s r) w.1 w.2

theorem quickCore_eq (r : Routes 10328) (s : Squares 8487 378) (w : ℤ × (Fin 378 → ℤ))
    (skip : ∀ m n, label m ≠ label n → r.tag m n = none) :
    quickCore r s w = (r.validRep && (r.violations == 0) &&
    Compute.accept (matrixSliced label r.tag r.left r.right)
      r.objCoeff r.normCoeff (tableCols s r) w.1 w.2) := by
  rw [quickCore,errors_eq r skip,assembled_eq,obj_eq,norm_eq]

def quick (ds ss ws : String) : Bool :=
  quickCore (routes ds.toUTF8) (squareInput ds.toUTF8 ss) (weights ws)

theorem quick_eq (ds ss ws : String) : quick ds ss ws = test ds ss ws := by
  unfold quick
  apply quickCore_eq
  intro m n h
  simp only [routes,if_neg h]

def quickCheck := quick ds ss ws

theorem quickCheck_eq : quickCheck = fullCheck := quick_eq ds ss ws
theorem quick_implication : quickCheck = true → QutritClaim :=
  fun h => implication (quickCheck_eq.symm.trans h)
theorem quick_minimum : quickCheck = true →
    IsLeast {x : ℝ | ∃ z : State, energy z = 1 ∧ purity z = x} (17/81) :=
  fun h => min_implication (quickCheck_eq.symm.trans h)

end R3.Magic.Certificate.R4
