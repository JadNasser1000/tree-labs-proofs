import Packed
namespace Q6
def ds : String := include_str "words.txt"
def ws : String := include_str "weights"
def parse (text : String) : List (Nat × Nat) :=
  ((text.trim.splitOn "\n").map fun s =>
    let vs := s.splitOn " "
    ((vs.headD "0").toNat?.getD 0, ((vs[1]?).getD "0").toNat?.getD 0))
def qs := parse (include_str "qs.txt")
def xs := (parse (include_str "cs6.txt")).map (fun p => (p.1,(p.2 : Int)))
def ys := (parse (include_str "cs10.txt")).map (fun p => (p.1,(p.2 : Int)))
end Q6

