import R3.ScatterProof
import R3.FourierFast

/-! Closed Boolean for the R4 witness. The word and coefficient strings are
    data only. Soundness holds even for arbitrary input strings. -/
namespace R3.Magic.Certificate.R4
open Sparse

def parseHex (s : String) : Int :=
  Int.ofNat <| s.toList.foldl (fun x c =>
    let d := c.toNat
    x * 16 + (if d ≤ 57 then d - 48 else d - 87)) 0

def letter (j : ℕ) : QP := (↑(j / 3), ↑(j % 3))
def getWord (digits : ByteArray) (offset : ℕ) {n : ℕ} : Word n :=
  fun i => letter ((digits[offset+i.val]?.getD 48).toNat - 48)

def affine (k : ℕ) (x : QP) : QP :=
  let a := letter (k / 81)
  let b := letter ((k / 9) % 9)
  let c := letter (k % 9)
  (a.1*x.1 + b.1*x.2 + c.1, a.2*x.1 + b.2*x.2 + c.2)

def actions := ((List.range 729).filter fun k =>
    let a := letter (k / 81)
    let b := letter ((k / 9) % 9)
    decide (a.1*b.2 ≠ a.2*b.1)).map affine

def key (a b : ℕ) := min a b * 2357947691 + max a b

/-- Look for the lexicographically first pair of count codes. The map g
    sends that candidate back to the input, possibly after swapping. -/
def canonical (m n : Counts) : ℕ × (QP → QP) :=
  actions.foldl (fun t g =>
    let v := key (code (m ∘ g)) (code (n ∘ g))
    if v < t.1 then (v,g) else t) (key (code m) (code n),id)

def lookup (keys : Array ℕ) (v : ℕ) : ℕ → ℕ → ℕ → Option (Fin 10328)
  | 0, _, _ => none
  | fuel+1, lo, hi =>
    let mid := (lo+hi)/2
    let val := keys[mid]?.getD 0
    if h : mid < 10328 then
      if v = val then some ⟨mid,h⟩
      else if v < val then lookup keys v fuel lo mid
      else lookup keys v fuel (mid+1) hi
    else none

def label (m : Counts) : Fin 243 :=
  let c := sig m
  ⟨((c 0).val + 3*((c 1).val + 3*((c 2).val + 3*((c 3).val + 3*(c 4).val)))) % 243,
    Nat.mod_lt _ (by decide)⟩

def wordCode (digits : ByteArray) (off : ℕ) : ℕ :=
  Fin.foldl 10 (fun s j => s + 11^((digits[off + j.val]?.getD 48).toNat - 48)) 0

def routes (digits : ByteArray) : Routes 10328 :=
  let l (i : Fin 10328) : Word 10 := getWord digits (20*i.val)
  let r (i : Fin 10328) : Word 10 := getWord digits (20*i.val+10)
  let keys := Array.ofFn fun i : Fin 10328 =>
    key (wordCode digits (20*i.val)) (wordCode digits (20*i.val+10))
  { left := l
    right := r
    tag := fun m n => if label m = label n then lookup keys (canonical m n).1 15 0 10328 else none
    move := fun m n => (canonical m n).2 }

def squareInput (digits : ByteArray) (text : String) : Squares 8487 378 :=
  let table := ((text.splitOn "\n").map fun s =>
    ((s.splitOn " ").map fun v => v.toInt?.getD 0).toArray).toArray
  { lhs := fun j => getWord digits (206560+10*j.val)
    rhs := fun j => getWord digits (206560+10*j.val+5)
    coeff := fun i j => ((table[i.val]?.getD #[])[j.val]?).getD 0 }

def weights (text : String) : Int × (Fin 378 → Int) :=
  let a := ((text.splitOn "\n").map parseHex).toArray
  (a[0]?.getD 0, fun i => a[i.val+1]?.getD 0)

def sliced (digits : ByteArray) :=
  let r := routes digits
  matrixSliced label r.tag r.left r.right

theorem sliced_eq (digits : ByteArray) : sliced digits = (routes digits).fourier := by
  unfold sliced Routes.fourier
  apply matrixSliced_eq
  intro m n h
  simp only [routes, if_neg h]

theorem key_swap (a b : ℕ) : key a b = key b a := by
  unfold key
  rw [min_comm,max_comm]

theorem canonical_swap (m n : Counts) : canonical m n = canonical n m := by
  unfold canonical
  conv_lhs =>
    arg 1
    ext v g
    rw [key_swap (code (m ∘ g))]
  rw [key_swap (code m)]

theorem tag_swap (digits : ByteArray) (m n : Counts) :
    (routes digits).tag m n = (routes digits).tag n m := by
  simp only [routes]
  rw [canonical_swap m n]
  by_cases he : label m = label n
  · rw [if_pos he, if_pos he.symm]
  · rw [if_neg he, if_neg (Ne.symm he)]

def tableCols {k l d : ℕ} (s : Squares d k) (r : Routes l) :=
  let t := s.fastTable r
  fun (j : Fin k) (i : Fin l) => (t[j.val]?.getD #[])[i.val]?.getD 0

theorem tableCols_eq {d k : ℕ} (s : Squares d k) (digits : ByteArray) :
    tableCols s (routes digits) = s.columns (routes digits) :=
  s.fastTable_eq _ (tag_swap digits)

def test (ds ss ws : String) : Bool :=
  let r := routes ds.toUTF8
  let s := squareInput ds.toUTF8 ss
  let w := weights ws
  r.validRep && (r.violations == 0) &&
    Compute.accept (sliced ds.toUTF8) r.objCoeff r.normCoeff (tableCols s r) w.1 w.2

theorem checked (ds ss ws : String) (h : test ds ss ws = true) : QutritClaim := by
  apply (routes ds.toUTF8).of_check (squareInput ds.toUTF8 ss) (weights ws).1 (weights ws).2
  simpa only [test,sliced_eq,tableCols_eq,Routes.check] using h

theorem minimum_checked (ds ss ws : String) (h : test ds ss ws = true) :
    IsLeast {x : ℝ | ∃ z : State, energy z = 1 ∧ purity z = x} (17/81) := by
  refine ⟨attain3, ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact checked ds ss ws h z hz

end R3.Magic.Certificate.R4
