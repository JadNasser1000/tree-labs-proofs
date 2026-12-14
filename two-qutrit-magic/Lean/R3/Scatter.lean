import Std
namespace R3.Magic.Certificate.Compute

def aggregate {d : Nat} (l : Nat) (atIndex : Fin d → Fin d → Nat)
    (x : Fin d → Int) : Array Int :=
  Fin.foldl d (fun acc a =>
    let v := x a
    if v == 0 then acc else
    let t := 2*v
    let row := Fin.foldl a.val (fun ys b =>
      let j : Fin d := ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩
      ys.modify (atIndex a j) (fun u => u + t * x j)) acc
    row.modify (atIndex a a) (fun u => u + v*v)) (Array.replicate l 0)
end R3.Magic.Certificate.Compute
