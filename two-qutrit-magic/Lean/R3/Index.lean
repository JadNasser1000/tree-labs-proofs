import R3.FastCheck
/-! Generate all images of each representative once. Hashing is just a hint:
    even a corrupt dictionary cannot make an illegal route pass. -/
namespace R3.Magic.Certificate.R4
open Sparse Compute
variable {d l k : ℕ}

def triangle (f : Fin d → Fin d → ℕ) : Fin d → Fin d → ℕ :=
  let a := Array.ofFn fun i : Fin d =>
    Array.ofFn fun j : Fin (i.val+1) => f i ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩
  fun i j => if j.val ≤ i.val then (a[i.val]?.getD #[])[j.val]?.getD 0 else f i j

theorem triangle_eq (f : Fin d → Fin d → ℕ) : triangle f = f := by
  funext i j
  let row (i : Fin d) := Array.ofFn fun j : Fin (i.val+1) =>
    f i ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩
  have hi : (Array.ofFn row)[i.val]?.getD #[] = row i := by
    rw [Array.getD_getElem?,dif_pos (by simp),Array.getElem_ofFn]
  change (if j.val ≤ i.val then ((Array.ofFn row)[i.val]?.getD #[])[j.val]?.getD 0 else f i j) = _
  split
  · rename_i h
    rw [hi]
    unfold row
    rw [Array.getD_getElem?,dif_pos (by rw [Array.size_ofFn]; exact Nat.lt_succ_of_le h),Array.getElem_ofFn]
  · rfl

def cached (s : Squares d k) (r : Routes l) :=
  let ix := triangle (fun a b => loc (s.cross r a b))
  let arr := Array.ofFn fun j : Fin k => aggregate l ix (s.coeff j)
  fun (j : Fin k) (i : Fin l) => (arr[j.val]?.getD #[])[i.val]?.getD 0

theorem cached_eq (s : Squares d k) (r : Routes l) : cached s r = tableCols s r := by
  simp only [cached,triangle_eq,tableCols,Squares.fastTable]

abbrev Dictionary := Std.HashMap ℕ (Fin 10328 × (QP → QP))

def images (r : Routes 10328) : Dictionary :=
  Fin.foldl 10328 (fun a i => actions.foldl (fun b g =>
    let enc (w : Word 10) := Fin.foldl 10 (fun s j =>
      let x := g (w j)
      s + 11^(3*x.1.val+x.2.val)) 0
    b.insert (key (enc (r.left i)) (enc (r.right i))) (i,g)) a) (∅ : Dictionary)

def indexed (r : Routes 10328) (t : Dictionary) : Routes 10328 :=
  { left := r.left
    right := r.right
    tag := fun m n => if label m = label n then (t.get? (key (code m) (code n))).map Prod.fst else none
    move := fun m n => ((t.get? (key (code m) (code n))).map Prod.snd).getD id }

theorem idx_swap (r : Routes 10328) (t : Dictionary) (m n : Counts) :
    (indexed r t).tag m n = (indexed r t).tag n m := by
  simp only [indexed]
  rw [key_swap (code m)]
  by_cases he : label m = label n
  · rw [if_pos he,if_pos he.symm]
  · rw [if_neg he,if_neg (Ne.symm he)]

def run (r : Routes 10328) (s : Squares 8487 378) (w : ℤ × (Fin 378 → ℤ)) :=
  r.validRep && (errors r == 0) &&
    Compute.accept (assembled r) (vector (objItems r)) (vector (normItems r)) (cached s r) w.1 w.2

theorem run_eq (r : Routes 10328) (s : Squares 8487 378) (w : ℤ × (Fin 378 → ℤ))
    (skip : ∀ m n, label m ≠ label n → r.tag m n = none)
    (sym : ∀ m n, r.tag m n = r.tag n m) :
    run r s w = r.check s w.1 w.2 := by
  have h : tableCols s r = s.columns r := s.fastTable_eq r sym
  have h' : matrixSliced label r.tag r.left r.right = r.fourier :=
    matrixSliced_eq _ _ _ _ skip
  simp only [run,cached_eq,assembled_eq,obj_eq,norm_eq,h,h',errors_eq r skip,Routes.check]

def indexTest (r : Routes 10328) (t : Dictionary) (s : Squares 8487 378)
    (w : ℤ × (Fin 378 → ℤ)) := run (indexed r t) s w

theorem index_sound (r : Routes 10328) (t : Dictionary) (s : Squares 8487 378)
    (w : ℤ × (Fin 378 → ℤ)) (h : indexTest r t s w = true) : QutritClaim := by
  apply (indexed r t).of_check s w.1 w.2
  have skip : ∀ m n, label m ≠ label n → (indexed r t).tag m n = none := by
    intro m n hn
    simp only [indexed, if_neg hn]
  rw [← run_eq _ _ w skip (idx_swap r t)]
  exact h

def indexCheck :=
  let r := routes ds.toUTF8
  indexTest r (images r) (squareInput ds.toUTF8 ss) (weights ws)

theorem index_implication : indexCheck = true → QutritClaim :=
  index_sound (routes ds.toUTF8) (images (routes ds.toUTF8)) (squareInput ds.toUTF8 ss) (weights ws)

theorem index_minimum (h : indexCheck = true) :
    IsLeast {x : ℝ | ∃ z : State, energy z = 1 ∧ purity z = x} (17/81) := by
  refine ⟨attain3, ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact index_implication h z hz

end R3.Magic.Certificate.R4
