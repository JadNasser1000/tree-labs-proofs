import R3.Reduce
import R3.Scatter

open Finset
namespace R3.Magic.Certificate.Compute
variable {l d : ℕ}

private def tracks (a b : Array ℤ) (f : ℕ → ℤ) : Prop :=
  b.size = a.size ∧ ∀ i, i < a.size → b[i]?.getD 0 = a[i]?.getD 0 + f i

private lemma fold_tracks (step : Array ℤ → Fin d → Array ℤ) (f : Fin d → ℕ → ℤ)
    (h : ∀ a j, tracks a (step a j) (f j)) (a : Array ℤ) :
    tracks a (Fin.foldl d step a) (fun i => ∑ j, f j i) := by
  induction d with
  | zero => simp [tracks]
  | succ d ih =>
    rw [Fin.foldl_succ_last]
    obtain ⟨he,ha⟩ := ih (fun x j => step x j.castSucc) (fun j => f j.castSucc)
      (fun x j => h x _) 
    obtain ⟨he',hb⟩ := h (Fin.foldl d (fun x j => step x j.castSucc) a) (Fin.last d)
    refine ⟨he'.trans he, ?_⟩
    intro i hi
    rw [hb _ (by rwa [he]),ha i hi,add_assoc]
    dsimp only
    rw [Fin.sum_univ_castSucc (fun j => f j i)]

private lemma mod_tracks (a : Array ℤ) (j : ℕ) (c : ℤ) :
    tracks a (a.modify j (fun x => x+c)) (fun i => if j = i then c else 0) := by
  refine ⟨Array.size_modify, ?_⟩
  intro i hi
  rw [Array.getElem?_modify, Array.getElem?_eq_getElem hi]
  split <;> simp_all

def rawRow (idx : Fin d → Fin d → ℕ) (x : Fin d → ℤ) (a : Fin d) (i : ℕ) : ℤ :=
  (∑ b : Fin a.val,
    let j : Fin d := ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩
    if idx a j = i then 2 * x a * x j else 0) +
  (if idx a a = i then x a * x a else 0)

theorem aggregate_eq (idx : Fin d → Fin d → ℕ) (x : Fin d → ℤ) (i : Fin l) :
    (aggregate l idx x)[i.val]?.getD 0 = ∑ a, rawRow idx x a i.val := by
  let step := fun (acc : Array ℤ) (a : Fin d) =>
    if x a == 0 then acc else
    (Fin.foldl a.val (fun ys b =>
      let j : Fin d := ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩
      ys.modify (idx a j) (fun u => u + 2 * x a * x j)) acc).modify
      (idx a a) (fun u => u + x a*x a)
  have hs (acc : Array ℤ) (a : Fin d) : tracks acc (step acc a) (rawRow idx x a) := by
    unfold step
    split
    · rename_i hz
      simp [tracks,rawRow,beq_iff_eq.mp hz]
    let j := fun b : Fin a.val => (⟨b.val, Nat.lt_trans b.isLt a.isLt⟩ : Fin d)
    obtain ⟨he,ha⟩ := fold_tracks
      (fun ys b => ys.modify (idx a (j b)) (fun u => u + 2*x a*x (j b)))
      (fun b i => if idx a (j b) = i then 2*x a*x (j b) else 0)
      (fun ys b => mod_tracks ys _ _) acc
    obtain ⟨he',hb⟩ := mod_tracks
      (Fin.foldl a.val (fun ys b => ys.modify (idx a (j b))
        (fun u => u + 2*x a*x (j b))) acc) (idx a a) (x a*x a)
    refine ⟨he'.trans he, ?_⟩
    intro i hi
    exact (hb i (by rwa [he])).trans (by rw [ha i hi,add_assoc]; rfl)
  have h := (fold_tracks step _ hs (Array.replicate l 0)).2 i.val (by simp)
  simpa only [Array.getElem?_replicate,if_pos i.isLt,Option.getD_some,zero_add] using h

def loc (p : Option (Fin l)) : ℕ := (p.map Fin.val).getD l
lemma loc_eq (p : Option (Fin l)) (i : Fin l) : loc p = i.val ↔ p = some i := by
  cases p with
  | none => simp [loc, i.isLt.ne']
  | some j => simp [loc,Fin.ext_iff]

lemma raw_eq (o : Fin d → Fin d → Option (Fin l)) (x : Fin d → ℤ)
    (a : Fin d) (i : Fin l) :
    rawRow (fun a b => loc (o a b)) x a i.val =
    ∑ b, if b < a then (if o a b = some i then 2*x a*x b else 0)
      else if a = b then (if o a b = some i then x a*x b else 0) else 0 := by
  let f := fun b => if o a b = some i then 2*x a*x b else (0 : ℤ)
  let g := fun b => if o a b = some i then x a*x b else (0 : ℤ)
  have cut : (∑ b : Fin a.val, f ⟨b.val,Nat.lt_trans b.isLt a.isLt⟩) =
      ∑ b : Fin d, if b < a then f b else 0 := by
    rw [Finset.sum_fin_eq_sum_range,Finset.sum_fin_eq_sum_range]
    refine sum_congr_of_eq_on_inter ?_ ?_ ?_
    · intro k hk hd
      exact (hd (mem_range.mpr (Nat.lt_trans (mem_range.mp hk) a.isLt))).elim
    · intro k hk hd
      have h := mem_range.mp hk
      have hn : ¬ k < a.val := fun hm => hd (mem_range.mpr hm)
      rw [dif_pos h, if_neg (show ¬ (⟨k,h⟩ : Fin d) < a from hn)]
    · intro k hk hd
      have h := mem_range.mp hd
      rw [dif_pos (mem_range.mp hk),dif_pos h,if_pos (show (⟨k,h⟩ : Fin d) < a from mem_range.mp hk)]
  simp only [rawRow, loc_eq]
  change (∑ b : Fin a.val, f ⟨b.val,Nat.lt_trans b.isLt a.isLt⟩) + g a = _
  rw [cut, ← sum_ite_eq (s := univ) (a := a) g |>.trans (if_pos (mem_univ a)), ← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  by_cases h : b < a
  · simp [h, h.ne',f]
  · simp [h,g]

theorem aggregate_column (o : Fin d → Fin d → Option (Fin l)) (x : Fin d → ℤ)
    (sym : ∀ a b, o a b = o b a) (i : Fin l) :
    (aggregate l (fun a b => loc (o a b)) x)[i.val]?.getD 0 = column o x (some i) := by
  rw [aggregate_eq, ← triangular_eq o sym]
  exact sum_congr rfl fun a _ => raw_eq o x a i

end R3.Magic.Certificate.Compute

namespace R3.Magic.Certificate.Squares
open Compute
variable {l d k : ℕ}

def fastTable (s : Squares d k) (r : Routes l) : Array (Array ℤ) :=
  Array.ofFn fun j : Fin k =>
    aggregate l (fun a b => loc (s.cross r a b)) (s.coeff j)

theorem fastTable_eq (s : Squares d k) (r : Routes l)
    (sym : ∀ m n, r.tag m n = r.tag n m) :
    (fun (j : Fin k) (i : Fin l) =>
      ((s.fastTable r)[j.val]?.getD #[])[i.val]?.getD 0) = s.columns r := by
  have hc (a b) : s.cross r a b = s.cross r b a := by
    unfold cross
    rw [sym,add_comm (multiplicity (s.rhs a)),add_comm (multiplicity (s.lhs a))]
  funext j i
  have hj : (s.fastTable r)[j.val]?.getD #[] =
      aggregate l (fun a b => loc (s.cross r a b)) (s.coeff j) := by
    unfold fastTable
    rw [Array.getD_getElem?,dif_pos (by simp),Array.getElem_ofFn]
  rw [hj,aggregate_column _ _ hc,columns_eq]
end R3.Magic.Certificate.Squares
