import R3.Scatter
open R3.Magic.Certificate.Compute
namespace Q6

abbrev O := Fin 10328
abbrev B := Fin 8487
abbrev J := Fin 378

def triangle (t : ByteArray) (a b : B) : Nat :=
  let offset := a.val*(a.val+1)+2*b.val
  (t[offset]?.getD 0).toNat + 105*(t[offset+1]?.getD 0).toNat - 1696

def row (s : String) : Array Int :=
  ((s.splitOn " ").map fun v => v.toInt?.getD 0).toArray

def lines (s : String) := (s.splitOn "\n").toArray

def entry (t : Array String) (j : J) := row (t[j.val]?.getD "")
def source (s : String) (j : J) : B → Int :=
  let x := entry (lines s) j
  fun k => x[k.val]?.getD 0
def target (c : String) (j : J) : O → Int :=
  let y := entry (lines c) j
  fun i => y[i.val]?.getD 0

def compareRow (tri : ByteArray) (s c : Array String) (j : J) : Bool :=
  let x := entry s j
  let y := entry c j
  let z := aggregate 10328 (triangle tri) (fun k => x[k.val]?.getD 0)
  z == y

@[noinline] def part (t s c : String) (start stop : Nat) : Bool :=
  let a := t.toUTF8
  let b := lines s
  let d := lines c
  Fin.foldl 378 (fun r i => r && (if start ≤ i.val ∧ i.val < stop then
    compareRow a b d i else true)) true
end Q6
