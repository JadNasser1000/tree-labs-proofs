import R3.Compute
import FastC

namespace Q6
open R3.Magic.Certificate.Compute
abbrev F3 := Fin 3
abbrev Pt := F3 × F3
abbrev W (n : Nat) := Fin n → Pt
abbrev Table := Std.HashMap Nat Nat
abbrev R := Nat × (F3 → Int)
abbrev Bin := Nat × Int
abbrev Tag := Option O
abbrev Item := Tag × Int

def point (n : Nat) : Pt := (Fin.ofNat 3 (n/3), Fin.ofNat 3 n)
def weight (x : Pt) : Nat := 11^(3*x.1.val + x.2.val)
def word (ds : ByteArray) (off : Nat) {n : Nat} : W n :=
  fun i => point ((ds[off+i.val]?.getD 48).toNat - 48)
def left (ds : ByteArray) (i : O) : W 10 := word ds (20*i.val)
def right (ds : ByteArray) (i : O) : W 10 := word ds (20*i.val+10)
def lhs (ds : ByteArray) (i : B) : W 5 := word ds (206560+10*i.val)
def rhs (ds : ByteArray) (i : B) : W 5 := word ds (206565+10*i.val)
def enc : {n : Nat} → W n → Nat
  | 0,_ => 0
  | _+1,w => weight (w 0) + enc (fun j => w j.succ)
def image (g : Fin 729) (x : Pt) : Pt :=
  let a := point (g.val / 81)
  let b := point ((g.val / 9) % 9)
  let c := point (g.val % 9)
  if a.1*b.2 = a.2*b.1 then x else
    (a.1*x.1+b.1*x.2+c.1,a.2*x.1+b.2*x.2+c.2)
def key (a b : Nat) := min a b * 2357947691 + max a b
def table (ds : ByteArray) : Table :=
  let perms := Array.ofFn fun g : Fin 729 =>
    Array.ofFn fun j : Fin 9 => weight (image g (point j.val))
  Fin.foldl 10328 (fun acc i =>
    Fin.foldl 729 (fun t g =>
      let perm := perms[g.val]?.getD #[]
      let e (off : Nat) := Fin.foldl 10 (fun s k =>
        s + (perm[((ds[off+k.val]?.getD 48).toNat-48)]?.getD 0)) 0
      t.insert (key (e (20*i.val)) (e (20*i.val+10))) (i.val*729+g.val)) acc)
    (Std.HashMap.emptyWithCapacity 4100000)
def raw (d : Table) (x y : Nat) := d.getD (key x y) 0
def idx (n : Nat) : O := Fin.ofNat 10328 (n/729)
def perm (n : Nat) : Fin 729 := Fin.ofNat 729 n
def color (m : Nat) : Fin 243 :=
  let a := m/11%11
  let b := m/121%11
  let c := m/1331%11
  let d := m/14641%11
  let e := m/161051%11
  let f := m/1771561%11
  let g := m/19487171%11
  let h := m/214358881%11
  let x := c+d+e
  let y := f+g+h
  let u := a+d+g
  let v := b+e+h
  Fin.ofNat 243 <| (x+2*y)%3 + 3*((u+2*v)%3 + 3*((x+y)%3 + 3*((u+v)%3 + 3*((d+h+2*(e+g))%3))))
def tag (d : Table) (x y : Nat) : Tag :=
  if color x = color y then some (idx (raw d x y)) else none

def reps (ds : ByteArray) (d : Table) :=
  allFin fun i : O => tag d (enc (left ds i)) (enc (right ds i)) == some i

def look (ds : ByteArray) (d : Table) (x y : Nat) : Bool :=
  let r := raw d x y
  let a := enc (image (perm r) ∘ left ds (idx r))
  let b := enc (image (perm r) ∘ right ds (idx r))
  (x == a && y == b) || (x == b && y == a)

def group (l : List Nat) (k : Fin 243) :=
  ((l.map fun n => (color n,n)).filter fun p => p.1 == k).map Prod.snd

def complete (ds : ByteArray) (d : Table) (l : List Nat) :=
  let bins := Array.ofFn (group l)
  l.all fun x => (bins[(color x).val]?.getD []).all (look ds d x)

def checkTri (ds t : ByteArray) (d : Table) :=
  let xs := Array.ofFn fun i : B => enc (lhs ds i)
  let ys := Array.ofFn fun i : B => enc (rhs ds i)
  allFin fun a : B => allFin fun j : Fin (a.val+1) =>
    let b : B := ⟨j.val,Nat.lt_of_lt_of_le j.isLt a.isLt⟩
    let x := xs[a.val]?.getD 0 + ys[b.val]?.getD 0
    let y := ys[a.val]?.getD 0 + xs[b.val]?.getD 0
    triangle t a b == ((tag d x y).map Fin.val).getD 10328

@[noinline] def checkRoutes (ds t : String) (l : List Nat) :=
  let b := ds.toUTF8
  let d := table b
  reps b d && checkTri b t.toUTF8 d && complete b d l

def push (x : Pt) (r : R) (j : F3) : R :=
  let h := x.2*j
  let u := r.2 (0-h)
  let v := r.2 (1-h)
  let w := r.2 (2-h)
  (weight (x.1,j)+r.1, fun k => if k = 0 then u else if k = 1 then v else w)
def add (r s : R) : R :=
  let u := r.2 0 + s.2 0
  let v := r.2 1 + s.2 1
  let w := r.2 2 + s.2 2
  (r.1, fun k => if k = 0 then u else if k = 1 then v else w)
def squash : List R → List R
  | [] => []
  | r::rs => match squash rs with
    | [] => [r]
    | s::ss => if r.1 = s.1 then (add r s)::ss else r::s::ss
def spread (x : Pt) (t : List R) : List R :=
  t.flatMap fun r => [push x r 0,push x r 1,push x r 2]
def expand : {n : Nat} → W n → List R
  | 0,_ => [(0,fun k => if k = 0 then 1 else 0)]
  | _+1,a => squash ((spread (a 0) (expand (fun j => a j.succ))).mergeSort (fun r s => r.1 ≤ s.1))
def trim (u : List R) := u.filter fun r => !(r.2 0 == r.2 1 && r.2 0 == r.2 2)
def cf (a b : F3 → Int) :=
  let t := a 0 + a 1 + a 2
  (3*a 0-t)*b 0 + (3*a 1-t)*b 1 + (3*a 2-t)*b 2
def buckets (t : List R) : Array (List R) :=
  t.foldr (fun r a => a.modify (color r.1).val (r :: ·)) (Array.replicate 243 [])
def terms (d : Table) (s t : List R) : List Item :=
  let g := buckets t
  s.flatMap fun p =>
    (g[(color p.1).val]?.getD []).map fun q => (some (idx (raw d p.1 q.1)),cf p.2 q.2)
def permute (t : Fin 4) (x : Pt) : Pt :=
  if t = 3 then (x.2,x.1) else (x.1+(Fin.ofNat 3 t.val)*x.2,x.2)
def cells (d : Table) (ds : ByteArray) (i : O) :=
  (List.finRange 4).flatMap fun t =>
    terms d (trim (expand (permute t ∘ left ds i))) (trim (expand (permute t ∘ right ds i)))
def build (xs : List Item) : Array Int :=
  xs.foldl (fun b p => b.modify ((p.1.map Fin.val).getD 10328) (· + p.2))
    (Array.replicate 10328 0)
def vec (xs : List Item) :=
  let a := build xs
  fun i : O => a[i.val]?.getD 0
def matrix (d : Table) (ds : ByteArray) :=
  let a := Array.ofFn (fun i => build (cells d ds i))
  fun i j : O => (a[i.val]?.getD #[])[j.val]?.getD 0
def norms (d : Table) (xs : List Bin) := xs.map fun p => (tag d p.1 p.1,p.2)
def obj (d : Table) (qs : List (Nat × Nat)) (xs : List Bin) :=
  qs.flatMap fun q => xs.map fun p => (tag d (q.1+p.1) (q.2+p.1),p.2)
def columns (c : String) :=
  let u := lines c
  let tab := Array.ofFn (entry u)
  fun (j : J) (i : O) => (tab[j.val]?.getD #[])[i.val]?.getD 0
def hex (s : String) : Int :=
  Int.ofNat <| s.toList.foldl (fun x c =>
    let d := c.toNat
    x * 16 + (if d ≤ 57 then d - 48 else d - 87)) 0
def wei (w : String) : Int × (J → Int) :=
  let a := ((w.splitOn "\n").map hex).toArray
  (a[0]?.getD 0,fun i => a[i.val+1]?.getD 0)
@[noinline] def verify (ds c w : String) (qs : List (Nat × Nat)) (xs ys : List Bin) :=
  let b := ds.toUTF8
  let d := table b
  let t := wei w
  let a := Array.ofFn (fun i => build (cells d b i))
  let h := build (obj d qs xs)
  let n := build (norms d ys)
  let u := lines c
  let z := Array.ofFn (entry u)
  accept (n := 10328) (k := 378)
    (fun i j => (a[i.val]?.getD #[])[j.val]?.getD 0)
    (fun i => h[i.val]?.getD 0)
    (fun i => n[i.val]?.getD 0)
    (fun j i => (z[j.val]?.getD #[])[i.val]?.getD 0) t.1 t.2
end Q6

