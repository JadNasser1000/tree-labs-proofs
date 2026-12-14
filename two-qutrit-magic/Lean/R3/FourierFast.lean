import R3.FourierCount
/-! An update by sorting and adjacent aggregation. We do not need to assume the
encodings are injective: the merge step also compares multiplicities. -/
open Finset
namespace R3.Magic.Certificate.Sparse

def code (m : Counts) : ℕ :=
  let r (i : F) := m (i,0) + 11 * (m (i,1) + 11 * m (i,2))
  r 0 + 1331 * (r 1 + 1331 * r 2)

def sortByCode (t : Table) : Table :=
  (((t.map fun r => (code r.1, r)).mergeSort (fun a b => a.1 ≤ b.1)).map Prod.snd)

lemma sort_perm (t : Table) : (sortByCode t).Perm t := by
  let T := t.map fun r => (code r.1,r)
  have h := (List.mergeSort_perm T fun a b => a.1 ≤ b.1).map Prod.snd
  have ht : T.map Prod.snd = t := by unfold T; rw [List.map_map]; exact List.map_id t
  rw [ht] at h
  exact h

def pointEq (m n : Counts) : Bool :=
  let r (i : F) := m (i,0) == n (i,0) && m (i,1) == n (i,1) && m (i,2) == n (i,2)
  r 0 && r 1 && r 2

lemma pointEq_spec (m n : Counts) : pointEq m n = true ↔ m = n := by
  constructor
  · simp only [pointEq, Bool.and_eq_true, beq_iff_eq]
    intro h
    funext x
    rcases x with ⟨x,y⟩
    have tr : ∀ i : F, i = 0 ∨ i = 1 ∨ i = 2 := by decide +kernel
    rcases tr x with rfl | rfl | rfl <;> rcases tr y with rfl | rfl | rfl <;> tauto
  · rintro rfl
    simp [pointEq]

def adjacent (r : Record) : Table → Table
  | [] => [r]
  | s :: rest =>
    if pointEq s.1 r.1 then pack s.1 (fun i => r.2 i + s.2 i) :: rest
    else r :: s :: rest

def squash : Table → Table
  | [] => []
  | r :: rest => adjacent r (squash rest)

def spread (x : QP) (t : Table) : Table :=
  t.flatMap fun r => [push x r 0, push x r 1, push x r 2]

def growFast (x : QP) (t : Table) : Table := squash (sortByCode (spread x t))

lemma act_adjacent (r : Record) (t : Table) (g : Counts → F → ℤ) :
    act (adjacent r t) g = contribute r g + act t g := by
  cases t with
  | nil => simp [adjacent]
  | cons s t =>
    simp only [adjacent, pointEq_spec]
    split_ifs with h
    · simp only [act_cons, pack_eq, contribute, add_mul, sum_add_distrib, h, add_assoc]
    · simp only [act_cons]

lemma act_squash (t : Table) (g : Counts → F → ℤ) : act (squash t) g = act t g := by
  induction t with
  | nil => rfl
  | cons s t ih => rw [squash, act_adjacent, ih, act_cons]

lemma act_growFast (x : QP) (t : Table) (g : Counts → F → ℤ) :
    act (growFast x t) g = act (grow x t) g := by
  rw [growFast, act_squash]
  have aux : act (sortByCode (spread x t)) g = act (spread x t) g :=
    ((sort_perm _).map _).sum_eq
  rw [aux]
  clear aux
  induction t with
  | nil => rfl
  | cons s t ih =>
    have e : spread x (s :: t) =
        push x s 0 :: push x s 1 :: push x s 2 :: spread x t := rfl
    simp only [e, act_cons, ih, grow, act_addRec]

def expandFast : {n : ℕ} → Word n → Table
  | 0, a => expand a
  | _+1, a => growFast (a 0) (expandFast (fun i => a i.succ))

theorem fast_correct {n : ℕ} (a : Word n) (g : Counts → F → ℤ) :
    act (expandFast a) g = act (expand a) g := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [expandFast, expand, act_growFast, act_grow, act_grow]
    exact sum_congr rfl fun _ _ => ih _ _

def trim (t : Table) : Table :=
  t.filter fun r => !(r.2 0 == r.2 1 && r.2 0 == r.2 2)

lemma trim_eq (t : Table) (g : Record → ℤ)
    (hz : ∀ r, r.2 0 = r.2 1 → r.2 0 = r.2 2 → g r = 0) :
    ((trim t).map g).sum = (t.map g).sum := by
  induction t with
  | nil => rfl
  | cons r t ih =>
    unfold trim at *
    rw [List.filter_cons]
    split_ifs with h
    · simp only [List.map_cons, List.sum_cons, ih]
    · simp at h
      simp only [List.map_cons, List.sum_cons, ih, hz r h.1 h.2, zero_add]

lemma const_left (c d : Triple) (h : c 0 = c 1) (k : c 0 = c 2) : coeff c d = 0 := by
  unfold coeff
  simp only [show ∀ f : F → ℤ, ∑ j, f j = f 0 + f 1 + f 2 from Fin.sum_univ_three,
    ← h, ← k]
  ring

lemma const_right (c d : Triple) (h : d 0 = d 1) (k : d 0 = d 2) : coeff c d = 0 := by
  unfold coeff
  simp only [show ∀ f : F → ℤ, ∑ j, f j = f 0 + f 1 + f 2 from Fin.sum_univ_three,
    ← h, ← k]
  ring

lemma row_trim (s t : Table) (g : Counts → Counts → ℤ) :
    row (trim s) (trim t) g = row s t g := by
  unfold row
  rw [trim_eq s]
  · congr 1
    apply List.map_congr_left
    intro c _
    apply trim_eq
    exact fun r h k => by rw [const_right _ _ h k, zero_mul]
  · intro c h k
    simp only [const_left _ _ h k, zero_mul, List.sum_map_zero]

def matrixFast {ι : Type*} [DecidableEq ι] (o : Counts → Counts → Option ι)
    (left right : ι → Word 10) (i j : ι) : ℤ :=
  ∑ t : Fin 4,
    row (trim (expandFast (frelabel t ∘ left i))) (trim (expandFast (frelabel t ∘ right i)))
      (fun m n => if o m n = some j then 1 else 0)

theorem matrixFast_eq {ι : Type*} [DecidableEq ι] (o : Counts → Counts → Option ι)
    (left right : ι → Word 10) : matrixFast o left right = matrix o left right := by
  funext i j
  simp only [matrixFast, matrix, row_trim]
  simp only [row_eq, fast_correct]

#print axioms matrixFast_eq
end R3.Magic.Certificate.Sparse

namespace R3.Magic.Certificate.Sparse

variable {N : ℕ}

/-- Cache signatures once per record. Only equal-signature records need
    enter the pair contraction when the orbit lookup enforces that rule. -/
def select (s : Fin N) (t : List (Fin N × Record)) : Table :=
  (t.filter fun r => r.1 == s).map Prod.snd

def buckets (χ : Counts → Fin N) (t : Table) : Array Table :=
  let tagged := t.map (fun r => (χ r.1, r))
  Array.ofFn fun s => select s tagged

lemma buckets_size (χ : Counts → Fin N) (t : Table) : (buckets χ t).size = N := by
  simp [buckets]

lemma buckets_get (χ : Counts → Fin N) (t : Table) (i : Fin N)
    (h : i.val < (buckets χ t).size) :
    (buckets χ t)[i.val] = t.filter (fun r => χ r.1 == i) := by
  unfold buckets
  rw [Array.getElem_ofFn]
  unfold select
  rw [List.filter_map, List.map_map]
  exact List.map_id _

lemma sum_select (χ : Counts → Fin N) (t : Table) (i : Fin N) (f : Record → ℤ)
    (hz : ∀ r, χ r.1 ≠ i → f r = 0) :
    ((t.filter (fun r => χ r.1 == i)).map f).sum = (t.map f).sum := by
  induction t with
  | nil => rfl
  | cons r t ih =>
    by_cases h : χ r.1 = i
    · simp [h, ih]
    · simp [h, ih, hz r h]

def rowSliced (χ : Counts → Fin N) (s t : Table) (g : Counts → Counts → ℤ) : ℤ :=
  let b := buckets χ t
  (s.map fun r =>
    let i := χ r.1
    let col := b[i.val]'(by dsimp [b]; rw [buckets_size]; exact i.isLt)
    (col.map fun d => coeff r.2 d.2 * g r.1 d.1).sum).sum

lemma rowSliced_eq (χ : Counts → Fin N) (s t : Table) (g : Counts → Counts → ℤ)
    (hz : ∀ m n, χ m ≠ χ n → g m n = 0) : rowSliced χ s t g = row s t g := by
  unfold rowSliced row
  dsimp only
  congr 1
  apply List.map_congr_left
  intro r _
  rw [buckets_get]
  apply sum_select
  intro d hd
  rw [hz _ _ (Ne.symm hd), mul_zero]

variable {ι : Type*} [DecidableEq ι]

def matrixSliced (χ : Counts → Fin N) (o : Counts → Counts → Option ι)
    (left right : ι → Word 10) (i j : ι) : ℤ :=
  ∑ t : Fin 4,
    rowSliced χ (trim (expandFast (frelabel t ∘ left i)))
      (trim (expandFast (frelabel t ∘ right i)))
      (fun m n => if o m n = some j then 1 else 0)

theorem matrixSliced_eq (χ : Counts → Fin N) (o : Counts → Counts → Option ι)
    (left right : ι → Word 10) (zero : ∀ m n, χ m ≠ χ n → o m n = none) :
    matrixSliced χ o left right = matrix o left right := by
  rw [← matrixFast_eq]
  funext i j
  apply sum_congr rfl
  intro t _
  apply rowSliced_eq
  intro m n h
  simp [zero _ _ h]

#print axioms matrixSliced_eq
end R3.Magic.Certificate.Sparse
