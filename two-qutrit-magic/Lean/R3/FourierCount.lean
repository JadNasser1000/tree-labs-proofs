import R3.Fourier

/-!
A sparse, executable version of the Fourier expansion. A record consists of a
multiplicity vector and three signed integer counts. Grouping is verified by
duality against arbitrary integer functions on multiplicities and phases.
-/
open Finset
namespace R3.Magic.Certificate.Sparse

abbrev Counts := QP → ℕ
abbrev Triple := F → ℤ
abbrev Record := Counts × Triple
abbrev Table := List Record

/-- Represent a triple by its three values. -/
def triple (g : Triple) : Triple :=
  let a := g 0
  let b := g 1
  let c := g 2
  fun i => if i = 0 then a else if i = 1 then b else c

lemma triple_eq (g : Triple) : triple g = g := by
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
    exact (show ∀ i : F, i = 0 ∨ i = 1 ∨ i = 2 by decide +kernel) i
  rcases hi with rfl | rfl | rfl <;> simp [triple, show (2 : F) ≠ 0 by decide, show (2 : F) ≠ 1 by decide]

/-- Package a record eagerly so each triple has only three stored values. -/
@[noinline] def pack (m : Counts) (g : Triple) : Record :=
  let a := g 0
  let b := g 1
  let c := g 2
  (m, fun i => if i = 0 then a else if i = 1 then b else c)

lemma pack_eq (m : Counts) (g : Triple) : pack m g = (m,g) :=
  congrArg (fun f => (m,f)) (triple_eq g)

def addRec (r : Record) : Table → Table
  | [] => [r]
  | s :: rest =>
    if s.1 = r.1 then pack s.1 (fun i => r.2 i + s.2 i) :: rest
    else s :: addRec r rest

def contribute (r : Record) (g : Counts → F → ℤ) : ℤ :=
  ∑ i, r.2 i * g r.1 i

def act (t : Table) (g : Counts → F → ℤ) : ℤ :=
  (t.map (fun r => contribute r g)).sum

@[simp] lemma act_nil (g : Counts → F → ℤ) : act [] g = 0 := rfl
@[simp] lemma act_cons (s : Record) (t : Table) (g : Counts → F → ℤ) :
    act (s :: t) g = contribute s g + act t g := by simp [act]

lemma act_addRec (s : Record) (t : Table) (g : Counts → F → ℤ) :
    act (addRec s t) g = contribute s g + act t g := by
  induction t with
  | nil => simp [addRec]
  | cons r t ih =>
    rw [addRec]
    split_ifs with h
    · simp only [act_cons, pack_eq, contribute, add_mul, sum_add_distrib, h, add_assoc]
    · simp only [act_cons, ih, add_left_comm]

def incr (m : Counts) (y : QP) : Counts :=
  fun x => (if y = x then 1 else 0) + m x

def push (x : QP) (r : Record) (j : F) : Record :=
  pack (incr r.1 (x.1,j)) (fun t => r.2 (t - x.2*j))

lemma contribute_push (x : QP) (r : Record) (j : F) (g : Counts → F → ℤ) :
    contribute (push x r j) g =
    contribute r (fun m t => g (incr m (x.1,j)) (x.2*j+t)) := by
  simp only [contribute, push, pack_eq]
  symm
  apply Fintype.sum_equiv (Equiv.addLeft (x.2*j))
  intro t
  simp

def grow (x : QP) : Table → Table
  | [] => []
  | r :: t => addRec (push x r 0) (addRec (push x r 1) (addRec (push x r 2) (grow x t)))

lemma act_grow (x : QP) (t : Table) (g : Counts → F → ℤ) :
    act (grow x t) g =
    ∑ j : F, act t (fun m p => g (incr m (x.1,j)) (x.2*j+p)) := by
  induction t with
  | nil => simp [grow]
  | cons r t ih =>
    simp only [grow, act_addRec, contribute_push, act_cons, ih, sum_add_distrib]
    simp only [show ∀ f : F → ℤ, ∑ j, f j = f 0 + f 1 + f 2 from Fin.sum_univ_three]
    abel

def expand : {n : ℕ} → Word n → Table
  | 0, _ => [(fun _ => 0, fun i => if i = 0 then 1 else 0)]
  | _+1, a => grow (a 0) (expand (fun i => a i.succ))

def out {n : ℕ} (a : Word n) (u : Fin n → F) : Word n :=
  fun i => ((a i).1, u i)
def exponent {n : ℕ} (a : Word n) (u : Fin n → F) : F :=
  ∑ i, (a i).2 * u i

lemma mult_zero (a : Word 0) : multiplicity a = (fun _ => 0) := by
  funext x
  simp [multiplicity]
lemma mult_succ {n : ℕ} (a : Word (n+1)) :
    multiplicity a = incr (multiplicity (fun i : Fin n => a i.succ)) (a 0) := by
  funext x
  unfold multiplicity incr
  rw [← Nat.cast_id ((univ.filter fun i => a i = x).card), ← sum_boole, Fin.sum_univ_succ]
  simp

theorem act_expand {n : ℕ} (a : Word n) (g : Counts → F → ℤ) :
    act (expand a) g = ∑ u : Fin n → F, g (multiplicity (out a u)) (exponent a u) := by
  induction n generalizing g with
  | zero => simp [expand, contribute, mult_zero, exponent, ite_mul]
  | succ n ih =>
    rw [expand, act_grow, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => F)),
      Fintype.sum_prod_type]
    apply sum_congr rfl
    intro j _
    rw [ih]
    apply sum_congr rfl
    intro u _
    rw [mult_succ]
    simp only [out, exponent, Fin.consEquiv_apply, Fin.cons_succ, Fin.cons_zero,
      Fin.sum_univ_succ]
    rfl

/-- Twice the real Fourier coefficient of one pair of grouped records. -/
def coeff (c d : Triple) : ℤ :=
  ∑ j, (3 * c j - ∑ i, c i) * d j

lemma coeff_eq (c d : Triple) :
    coeff c d = ∑ i, ∑ j, c i * (d j * ((if i = j then 3 else 0) - 1)) := by
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [mul_sub, mul_ite, mul_zero, mul_one, sum_sub_distrib, sum_ite_eq',
    mem_univ, if_true, ← sum_mul]
  ring

/-- Collapse a row against a function on pairs of output multisets. -/
def row (t u : Table) (g : Counts → Counts → ℤ) : ℤ :=
  (t.map (fun c => (u.map (fun d => coeff c.2 d.2 * g c.1 d.1)).sum)).sum

lemma row_eq (t u : Table) (g : Counts → Counts → ℤ) :
    row t u g =
    act t (fun m i => act u (fun n j => ((if i = j then 3 else 0) - 1) * g m n)) := by
  unfold row act
  congr 1
  apply List.map_congr_left
  intro c _
  unfold contribute
  induction u with
  | nil => simp
  | cons d u ih =>
    simp only [List.map_cons, List.sum_cons, ih, mul_add, sum_add_distrib]
    congr 1
    rw [coeff_eq]
    simp only [sum_mul, mul_sum, mul_assoc]

theorem row_expand (a b : Word 10) (g : Counts → Counts → ℤ) :
    row (expand a) (expand b) g =
    ∑ u : Choices, ∑ v : Choices, fweight a b u v *
      g (multiplicity (fout a u)) (multiplicity (fout b v)) := by
  rw [row_eq, act_expand]
  simp_rw [act_expand]
  rfl

variable {ι : Type*} [DecidableEq ι]

def matrix (o : Counts → Counts → Option ι)
    (left right : ι → Word 10) (i j : ι) : ℤ :=
  ∑ t : Fin 4,
    row (expand (frelabel t ∘ left i)) (expand (frelabel t ∘ right i))
      (fun m n => if o m n = some j then 1 else 0)

theorem matrix_eq (o : Counts → Counts → Option ι) (left right : ι → Word 10) :
    matrix o left right =
      fourierMatrix (fun a b => o (multiplicity a) (multiplicity b)) left right := by
  funext i j
  simp only [matrix, fourierMatrix, row_expand, frow, mul_ite, mul_one, mul_zero]

variable [Fintype ι] {o : Counts → Counts → Option ι}
    {left right : ι → Word 10} {z : State} {y : ι → ℝ}

/-- The fixed relation for the recursively grouped Fourier matrix. -/
theorem fixed (e : Ensemble z)
    (mom : ∀ a b : Word 10,
      e.moment a b = (((o (multiplicity a) (multiplicity b)).elim 0 y : ℝ) : ℂ))
    (rep : ∀ i, o (multiplicity (left i)) (multiplicity (right i)) = some i) :
    ∀ i, (∑ j, (matrix o left right i j : ℝ) * y j) = (8 * 59049 : ℝ) * y i := by
  rw [matrix_eq]
  exact fourierFixed e mom rep

#print axioms fixed
end R3.Magic.Certificate.Sparse
