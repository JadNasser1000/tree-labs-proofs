import ExpandProof
open Finset
open R3.Magic R3.Magic.Certificate
namespace Q6
set_option maxHeartbeats 180000
set_option maxRecDepth 750
set_option Elab.async false

theorem bin_get (t : List R) (k : Fin 243) :
    (buckets t)[k.val]?.getD [] = t.filter (fun r => color r.1 == k) := by
  have e (l : List R) : (buckets l).size = 243 := by
    induction l with
    | nil => simp [buckets]
    | cons r u ih =>
      change ((buckets u).modify (color r.1).val (r :: ·)).size = _
      rw [Array.size_modify,ih]
  induction t with
  | nil => simp [buckets,k.isLt]
  | cons r u ih =>
    change ((buckets u).modify (color r.1).val (r :: ·))[k.val]?.getD [] = _
    rw [Array.getElem?_modify,List.filter_cons]
    have a := Array.getElem?_eq_getElem (show k.val < (buckets u).size by rw [e]; exact k.isLt)
    rw [a] at ih
    rw [a]
    by_cases h : color r.1 = k
    · simp [h,← ih]
    · have hh : (color r.1).val ≠ k.val := fun he => h (Fin.ext he)
      simp [h,← ih,hh]

theorem filter_sum (t : List R) (r : R) (d : Table) (j : O) :
    ((t.filter fun u => color u.1 == color r.1).map fun u =>
       cf r.2 u.2 * (if some (idx (raw d r.1 u.1)) = some j then (1:ℤ) else 0)).sum =
    (t.map fun u => cf r.2 u.2 * (if tag d r.1 u.1 = some j then (1:ℤ) else 0)).sum := by
  induction t with
  | nil => rfl
  | cons u v ih =>
    by_cases h : color r.1 = color u.1
    · rw [List.filter_cons,if_pos (beq_iff_eq.mpr h.symm),List.map_cons,List.map_cons,
        List.sum_cons,List.sum_cons,ih]
      simp only [tag,if_pos h]
    · rw [List.filter_cons,if_neg (mt beq_iff_eq.mp (Ne.symm h)),List.map_cons,
        List.sum_cons,ih]
      simp only [tag,if_neg h,reduceCtorEq,if_false,mul_zero,zero_add]

theorem terms_eq (d : Table) (s t : List R) (j : O) :
    ((terms d s t).map fun p => p.2 * (if p.1 = some j then 1 else 0)).sum =
    integralRow s t (fun m n => if tag d m n = some j then 1 else 0) := by
  unfold terms integralRow
  rw [R4.sum_flat]
  congr 1
  apply List.map_congr_left
  intro r _
  rw [bin_get,List.map_map]
  exact filter_sum _ _ _ _

theorem pair_eq (s : ByteArray) (d : Table) (a b : Word 10) (j : O) :
    integralRow (trim (expand a)) (trim (expand b))
      (fun m n => if tag d m n = some j then 1 else 0) =
    Sparse.row (Sparse.expand a) (Sparse.expand b)
      (fun m n => if (routes s d).tag m n = some j then 1 else 0) := by
  rw [rowTrim,row_eq,Sparse.row_eq,eexpand]
  simp_rw [eexpand]
  rfl

theorem build_eq (xs : List Item) : build xs = R4.build xs := rfl

theorem permute_eq (t : Fin 4) : permute t = frelabel t := by
  funext x
  exact (show ∀ t : Fin 4, ∀ x : QP, permute t x = frelabel t x by decide +kernel) t x


def matFrom {n : ℕ} (f : Fin n → Array ℤ) : Fin n → Fin n → ℤ :=
  let a := Array.ofFn f
  fun i j => (a[i.val]?.getD #[])[j.val]?.getD 0

theorem from_eq (s : ByteArray) (d : Table) : matrix d s = matFrom (fun i => build (cells d s i)) := rfl

theorem mat_from_get {n : ℕ} (f : Fin n → Array ℤ) (i j : Fin n) : matFrom f i j = (f i)[j.val]?.getD 0 := by
  have h : (Array.ofFn f)[i.val]?.getD #[] = f i := by
    rw [Array.getD_getElem?,dif_pos (by simp),Array.getElem_ofFn]
  simp only [matFrom,h]

theorem matrix_get (s : ByteArray) (d : Table) (i j : O) :
    matrix d s i j = (build (cells d s i))[j.val]?.getD 0 := by
  rw [from_eq,mat_from_get]

theorem piece (s : ByteArray) (d : Table) (i j : O) (t : Fin 4) :
    ((terms d (trim (expand (permute t ∘ left s i))) (trim (expand (permute t ∘ right s i)))).map
      (fun p => p.2 * (if p.1 = some j then 1 else 0))).sum =
    Sparse.row (Sparse.expand (frelabel t ∘ (routes s d).left i))
      (Sparse.expand (frelabel t ∘ (routes s d).right i))
      (fun m n => if (routes s d).tag m n = some j then 1 else 0) := by
  change _ = Sparse.row (Sparse.expand (frelabel t ∘ left s i))
      (Sparse.expand (frelabel t ∘ right s i))
      (fun m n => if (routes s d).tag m n = some j then 1 else 0)
  rw [terms_eq,permute_eq]
  exact pair_eq s d (frelabel t ∘ left s i) (frelabel t ∘ right s i) j

theorem matrix_eq (s : ByteArray) (d : Table) : matrix d s = (routes s d).fourier := by
  funext i j
  rw [matrix_get,build_eq,R4.build_eq,cells,R4.sum_flat,
    ← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  unfold Routes.fourier Sparse.matrix
  apply sum_congr rfl
  intro t _
  exact piece s d i j t
end Q6
