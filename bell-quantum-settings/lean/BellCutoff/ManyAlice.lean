module
public import BellCutoff.Cylinder
public import BellCutoff.Qubit

@[expose] public section
namespace BellCutoff.ManyAlice
open Partition Five
noncomputable section

def zeroCell (n a : Nat) : Cell n a := Sum.inr ⟨fun _ => 0, by
  rintro ⟨⟨i,v⟩,eq⟩
  have he := congrFun eq (pred i)
  have hz : (1 : A a) ≠ 0 := by intro f; have := congrArg Fin.val f; simp at this
  simp [line,pred_ne,hz] at he⟩

def prescribed {n a : Nat} (c : Cell n a) (j : X n) : Option (A a) :=
  match c with
  | .inl i => if j=i then none else some (if j=pred i then 1 else 0)
  | .inr p => some (p.val j)

def alice {n a} (j : X n) (z : A a) : Mat :=
  if j=0 then (if z=0 then diagonal 1 0 else if z=1 then diagonal 0 1 else 0)
  else if j=1 then (if z=0 then tilted 0 1 else if z=1 then tilted 0 (-1) else 0)
  else if z=0 then 1 else 0

def miss {n a} (c : Cell n a) (b : Mat) (j : X n) : ℚ :=
  match prescribed c j with | none => 0 | some z => born 1 b - born (alice j z) b

def cellScore {n a} (c : Cell n a) (b : Mat) : ℚ := born 1 b - ∑ j, miss c b j

def bob {n a} (c : Cell n a) : Mat := by
  classical exact if c = Sum.inl 1 then 1 else if c = Sum.inl 2 then tilted (3/5) (-4/5)
      else if c = zeroCell n a then tilted (3/5) (4/5) else 0

theorem pred_one (n : Nat) : pred (1 : X n) = 0 := by apply Fin.ext; simp [pred]
theorem pred_two (n : Nat) : pred (2 : X n) = 1 := by apply Fin.ext; simp [pred, Nat.mod_eq_of_lt (by omega : 2 < n+3)]

private theorem sum_two {n} (f : X n → ℚ) (h : ∀ j, j ≠ 0 → j ≠ 1 → f j = 0) :
    ∑ j, f j = f 0 + f 1 := by
  classical
  have h01 : (0:X n) ≠ 1 := by intro e; have := congrArg Fin.val e; simp at this
  have hs : ({0,1} : Finset (X n)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hs (fun j _ hj => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    exact h j hj.1 hj.2)]
  simp [h01]

theorem cell_values (n a : Nat) :
    cellScore (Sum.inl 1 : Cell n a) 1 = 1/2 ∧
    cellScore (Sum.inl 2 : Cell n a) (tilted (3/5) (-4/5)) = 7/20 ∧
    cellScore (zeroCell n a) (tilted (3/5) (4/5)) = 7/20 := by
  have h01 : (0:X n) ≠ 1 := by intro e; have := congrArg Fin.val e; simp at this
  have h02 : (0:X n) ≠ 2 := by intro e; have := congrArg Fin.val e; simp [Nat.mod_eq_of_lt (by omega : 2 < n+3)] at this
  have h12 : (1:X n) ≠ 2 := by intro e; have := congrArg Fin.val e; simp [Nat.mod_eq_of_lt (by omega : 2 < n+3)] at this
  have ha : (0:A a) ≠ 1 := by intro e; have := congrArg Fin.val e; simp at this
  have hline (i : X n) (hi : i=1 ∨ i=2) (b : Mat) (j : X n) (hj : j≠0) (hj' : j≠1) :
      miss (Sum.inl i : Cell n a) b j = 0 := by
    obtain rfl|rfl := hi
    · simp [miss,prescribed,hj',pred_one,hj,alice]
    · by_cases h : j=2 <;> simp [miss,prescribed,h,hj',pred_two,hj,alice]
  have hzero (b : Mat) (j : X n) (hj : j≠0) (hj' : j≠1) :
      miss (zeroCell n a) b j = 0 := by simp [miss,prescribed,zeroCell,alice,hj,hj']
  unfold cellScore
  rw [sum_two _ (hline 1 (Or.inl rfl) _), sum_two _ (hline 2 (Or.inr rfl) _), sum_two _ (hzero _)]
  simp only [miss, prescribed, zeroCell, pred_one, pred_two, alice,
    h01, h01.symm, h02, h12, ha.symm, ↓reduceIte]
  decide +kernel

theorem raw_violation (n a : Nat) : ∑ c : Cell n a, cellScore c (bob c) = 6/5 := by
  classical
  let l : Cell n a := Sum.inl 1
  let m : Cell n a := Sum.inl 2
  let z := zeroCell n a
  have lm : l ≠ m := by
    change Sum.inl (1:X n) ≠ Sum.inl (2:X n)
    intro eq
    have := congrArg Fin.val (Sum.inl.inj eq)
    simp [Nat.mod_eq_of_lt (by omega : 2 < n+3)] at this
  have lz : l ≠ z := by exact Sum.inl_ne_inr
  have mz : m ≠ z := by exact Sum.inl_ne_inr
  have hb (c : Cell n a) (hl : c≠l) (hm : c≠m) (hz : c≠z) : cellScore c (bob c) = 0 := by
    have b0 : bob c = 0 := by
      change (if c=l then _ else if c=m then _ else if c=z then _ else _) = _
      simp [hl,hm,hz]
    have hmiss (j : X n) : miss c 0 j = 0 := by
      unfold miss; split <;> simp [born]
    simp [cellScore,b0,hmiss,born]
  have hs : ({l,m,z} : Finset (Cell n a)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hs (fun c _ hc => by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hc
    exact hb c hc.1 hc.2.1 hc.2.2)]
  have vals := cell_values n a
  have bl : bob l = 1 := by change (if l=l then _ else _) = _; rw [ite_eq_left rfl]
  have bm : bob m = tilted (3/5) (-4/5) := by change (if m=l then _ else if m=m then _ else _) = _; simp [lm.symm]
  have bz : bob z = tilted (3/5) (4/5) := by change (if z=l then _ else if z=m then _ else if z=z then _ else _) = _; simp [lz.symm,mz.symm]
  have hu : l ∉ ({m,z} : Finset (Cell n a)) := by simp [lm,lz]
  have hv : m ∉ ({z} : Finset (Cell n a)) := by simpa using mz
  rw [Finset.sum_insert hu, Finset.sum_insert hv, Finset.sum_singleton, bl,bm,bz,
    vals.1,vals.2.1,vals.2.2]
  norm_num

end
end BellCutoff.ManyAlice
