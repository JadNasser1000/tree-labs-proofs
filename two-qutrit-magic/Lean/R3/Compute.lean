import Std

/-! Pure total integer checker. The executable and soundness proof share these definitions. -/
namespace R3.Magic.Certificate.Compute

def total {n : Nat} (f : Fin n → Int) : Int :=
  Fin.foldl n (fun v i => v + f i) 0

def memo {n : Nat} (f : Fin n → Int) : Fin n → Int :=
  let a := Array.ofFn f
  fun i => a[i.val]?.getD 0

def allFin {n : Nat} (p : Fin n → Bool) : Bool :=
  Fin.foldl n (fun b i => b && p i) true

def mv {n : Nat} (A : Fin n → Fin n → Int) (x : Fin n → Int) : Fin n → Int :=
  (fun j => total (fun i =>
    let c := A i j
    if c == 0 then 0 else c * x i))

def initial {n k : Nat} (H I : Fin n → Int) (C : Fin k → Fin n → Int)
    (q : Int) (w : Fin k → Int) : Fin n → Int :=
  (fun i => q * (81 * H i - 17 * I i) -
    total (fun j => let c := C j i; if c == 0 then 0 else c * w j))

def zeros {n : Nat} (x y z : Fin n → Int) :=
  allFin (fun i => 18 * z i + (3 * 472392) * y i - (472392 * 472392) * x i == 0)

def accept {n k : Nat} (A : Fin n → Fin n → Int) (H I : Fin n → Int)
    (C : Fin k → Fin n → Int) (q : Int) (w : Fin k → Int) : Bool :=
  let x := Array.ofFn (initial H I C q w)
  let y := Array.ofFn (mv A (fun i => x[i.val]?.getD 0))
  let z := Array.ofFn (mv A (fun i => y[i.val]?.getD 0))
  decide (0 < q) && allFin (fun j => decide (0 < w j)) &&
    zeros (n := n) (fun i => x[i.val]?.getD 0) (fun i => y[i.val]?.getD 0) (fun i => z[i.val]?.getD 0)

end R3.Magic.Certificate.Compute
