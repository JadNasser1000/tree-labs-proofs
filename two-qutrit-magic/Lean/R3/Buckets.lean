import R3.Concrete
open Finset
namespace R3.Magic.Certificate.R4
open Sparse

def counts : List QP → ℕ → List (Counts × ℤ)
  | [], k => if k = 0 then [(fun _ => 0,1)] else []
  | x::xs, k => (List.range (k+1)).flatMap fun j =>
    (counts xs (k-j)).map (fun r => (Degree.raise x j r.1, (k.choose j : ℤ)*r.2))

lemma sum_flat {α β : Type} (xs : List α) (f : α → List β) (g : β → ℤ) :
    ((xs.flatMap f).map g).sum = (xs.map (fun x => ((f x).map g).sum)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons,ih]

lemma counts_eq (xs : List QP) (k : ℕ) (g : Counts → ℤ) :
    ((counts xs k).map fun r => r.2 * g r.1).sum = Degree.fold xs k g := by
  induction xs generalizing k g with
  | nil => by_cases h : k = 0 <;> simp [h, counts, Degree.fold]
  | cons x xs ih =>
    rw [counts,Degree.fold,sum_flat, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    apply sum_congr rfl
    intro j _
    simp only [List.map_map]
    rw [← ih]
    simp only [Function.comp_def,mul_assoc]
    exact List.sum_map_mul_left _ (fun r : Counts × ℤ => r.2 * g (Degree.raise x j r.1)) _

def normItems (r : Routes 10328) :=
  (counts Degree.points 10).map (fun p => (r.tag p.1 p.1,p.2))
def objItems (r : Routes 10328) :=
  let t := counts Degree.points 6
  Degree.points.flatMap fun x =>
    Degree.points.flatMap fun y =>
    Degree.points.flatMap fun u =>
    Degree.points.flatMap fun v =>
      let q := (x,y,u,v)
      t.map fun p => (r.tag (multiplicity (quartetWord q) + p.1)
         (multiplicity (quartetWord (shifted4 q)) + p.1),p.2)

abbrev Bucket := List (Counts × ℤ)
def bins (s : Bucket) : Array Bucket :=
  let t := s.map fun p => (label p.1,p)
  Array.ofFn fun j : Fin 243 => (t.filter fun p => p.1 == j).map Prod.snd

lemma get_bin (s : Bucket) (i : Fin 243) :
    (bins s)[i.val]?.getD [] = s.filter (fun p => label p.1 == i) := by
  unfold bins
  rw [Array.getD_getElem?,dif_pos (by simp),Array.getElem_ofFn]
  rw [List.filter_map,List.map_map]
  exact List.map_id _

def bad (r : Routes 10328) (m n : Counts) : ℤ := if r.legal m n then 0 else 1

variable (r : Routes 10328)
    (skip : ∀ m n, label m ≠ label n → r.tag m n = none)

include skip in
lemma bad_zero (m n : Counts) (h : label m ≠ label n) :
    bad r m n = 0 := by
  have hm : sig m ≠ sig n := by
    intro e
    exact h (by unfold label; simp only [e])
  unfold bad Routes.legal
  rw [skip _ _ h]
  simp [hm]

include skip in
lemma bin_sum (s : Bucket) (m : Counts) :
    (((bins s)[(label m).val]?.getD []).map (fun p => p.2 * bad r m p.1)).sum =
      (s.map (fun p => p.2 * bad r m p.1)).sum := by
  rw [get_bin]
  induction s with
  | nil => simp
  | cons x xs ih =>
    by_cases h : label x.1 = label m
    · simp [h,ih]
    · simp [h,ih,bad_zero r skip m x.1 (Ne.symm h)]

def errors :=
  let s := counts Degree.points 10
  let b := bins s
  (s.map fun p => p.2 *
      ((b[(label p.1).val]?.getD []).map (fun t => t.2 * bad r p.1 t.1)).sum).sum

include skip in
theorem errors_eq : errors r = r.violations := by
  unfold errors
  simp only [bin_sum r skip]
  have h (m) : ((counts Degree.points 10).map fun t => t.2 * bad r m t.1).sum =
      degreeSum 10 (bad r m) := counts_eq _ _ _
  simp_rw [h]
  exact counts_eq Degree.points 10 (fun m => degreeSum 10 (bad r m))

end R3.Magic.Certificate.R4
