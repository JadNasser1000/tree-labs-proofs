import R3.Buckets

namespace R3.Magic.Certificate.R4
open Sparse Compute
abbrev Item (l : ℕ) := Option (Fin l) × ℤ
variable {l : ℕ}

def collect (a : Array ℤ) (xs : List (Item l)) : Array ℤ :=
  xs.foldl (fun b p => b.modify (loc p.1) (· + p.2)) a

theorem collect_get (xs : List (Item l)) (a : Array ℤ) (h : a.size = l) (i : Fin l) :
    (collect a xs)[i.val]?.getD 0 = a[i.val]?.getD 0 +
      (xs.map fun p => if p.1 = some i then p.2 else 0).sum := by
  induction xs generalizing a with
  | nil => simp [collect]
  | cons p ps ih =>
    change (collect (a.modify (loc p.1) (· + p.2)) ps)[i.val]?.getD 0 = _
    rw [ih _ (by rw [Array.size_modify,h]),Array.getElem?_modify,
      Array.getElem?_eq_getElem (show i.val < a.size by rw [h]; exact i.isLt),
      List.map_cons,List.sum_cons]
    simp only [loc_eq]
    split <;> simp [add_assoc]

def build (xs : List (Item l)) := collect (Array.replicate l 0) xs

theorem build_eq (xs : List (Item l)) (i : Fin l) :
    (build xs)[i.val]?.getD 0 =
      (xs.map fun p => p.2 * (if p.1 = some i then 1 else 0)).sum := by
  rw [build, collect_get _ _ (by simp),Array.getElem?_replicate,if_pos i.isLt]
  simp only [Option.getD_some,zero_add,mul_ite,mul_one,mul_zero]

def fourierItems (o : Counts → Counts → Option (Fin l)) (s t : Table) : List (Item l) :=
  let b := buckets label t
  s.flatMap fun r =>
    let i := label r.1
    let col := b[i.val]'(by dsimp [b]; rw [buckets_size]; exact i.isLt)
    col.map fun d => (o r.1 d.1,Sparse.coeff r.2 d.2)

theorem fourierItems_eq (o : Counts → Counts → Option (Fin l)) (s t : Table) (i : Fin l) :
    ((fourierItems o s t).map fun p => p.2 * (if p.1 = some i then 1 else 0)).sum =
      rowSliced label s t (fun m n => if o m n = some i then 1 else 0) := by
  unfold fourierItems rowSliced
  rw [sum_flat]
  simp only [List.map_map,Function.comp_def]

def rowItems (r : Routes l) (i : Fin l) : List (Item l) :=
  (List.finRange 4).flatMap fun t =>
    fourierItems r.tag (trim (expandFast (frelabel t ∘ r.left i)))
      (trim (expandFast (frelabel t ∘ r.right i)))

theorem rowItems_eq (r : Routes l) (i j : Fin l) :
    (build (rowItems r i))[j.val]?.getD 0 = matrixSliced label r.tag r.left r.right i j := by
  rw [build_eq, rowItems,sum_flat, ← List.sum_toFinset _ (List.nodup_finRange _),
    List.toFinset_finRange]
  exact Finset.sum_congr rfl fun t _ => fourierItems_eq _ _ _ _

theorem normItems_eq (r : Routes 10328) (i : Fin 10328) :
    (build (normItems r))[i.val]?.getD 0 = r.normCoeff i := by
  rw [build_eq,normItems]
  simp only [List.map_map,Function.comp_def]
  exact counts_eq Degree.points 10 (fun m => if r.tag m m = some i then 1 else 0)

theorem objItems_eq (r : Routes 10328) (i : Fin 10328) :
    (build (objItems r))[i.val]?.getD 0 = r.objCoeff i := by
  rw [build_eq,objItems]
  simp only [sum_flat,Degree.points_sum,List.map_map,Function.comp_def,Routes.objCoeff,
    Tuple4,Fintype.sum_prod_type]
  iterate 8 (apply Finset.sum_congr rfl; intro _ _)
  rename_i a _ b _ c _ d _ e _ f _ g _ h _
  let q : Tuple4 := ((a,b),(c,d),(e,f),(g,h))
  exact counts_eq Degree.points 6 (fun t =>
    if r.tag (multiplicity (quartetWord q) + t)
      (multiplicity (quartetWord (shifted4 q)) + t) = some i then 1 else 0)

end R3.Magic.Certificate.R4
