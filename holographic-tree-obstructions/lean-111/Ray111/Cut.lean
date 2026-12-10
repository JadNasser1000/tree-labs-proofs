module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Tauto

/-!
# Weighted cuts and min-cut functions with repeated terminals

A weighted graph on the vertex type `V` is given by a finite set `F : Finset (Sym2 V)` of
unordered pairs (the edges) and a weight function `w : Sym2 V → ℝ`.  A *spin assignment*
`σ : V → Bool` is the indicator function of a vertex set.  Terminals are given by a partial
colouring `c : V → Option L`; any label may be carried by any number of vertices.
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Ray111

open Finset

/-- `xr a b` is `1` if the two spins differ and `0` otherwise. -/
def xr (a b : Bool) : ℕ := if a = b then 0 else 1

theorem xr_comm (a b : Bool) : xr a b = xr b a := by cases a <;> cases b <;> rfl

@[simp] theorem xr_self (a : Bool) : xr a a = 0 := by simp [xr]

variable {V : Type*} {L : Type*}

/-- `crossN σ e` is `1` if the endpoints of the edge `e` get different spins, else `0`. -/
def crossN (σ : V → Bool) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun x y => xr (σ x) (σ y), fun x y => xr_comm (σ x) (σ y)⟩

@[simp] theorem crossN_mk (σ : V → Bool) (x y : V) : crossN σ s(x, y) = xr (σ x) (σ y) := rfl

/-- Total weight of the edges of `F` cut by `σ`. -/
def cutWeight (F : Finset (Sym2 V)) (w : Sym2 V → ℝ) (σ : V → Bool) : ℝ :=
  ∑ e ∈ F, (crossN σ e : ℝ) * w e

/-- `σ` respects the boundary condition for the label set `I`: a coloured vertex has spin
`true` exactly when its label lies in `I`.  (Uncoloured vertices are free.) -/
def Respects [DecidableEq L] (c : V → Option L) (I : Finset L) (σ : V → Bool) : Prop :=
  ∀ v l, c v = some l → σ v = decide (l ∈ I)

open Classical in
theorem respects_nonempty [Fintype V] [DecidableEq V] [DecidableEq L] (c : V → Option L)
    (I : Finset L) :
    ((univ : Finset (V → Bool)).filter (fun σ => Respects c I σ)).Nonempty := by
  refine ⟨fun v => (c v).elim false (fun l => decide (l ∈ I)), ?_⟩
  simp only [mem_filter, mem_univ, true_and]
  intro v l h
  simp [h]

open Classical in
/-- The min-cut function: the minimum of `cutWeight` over all spin assignments respecting the
boundary condition of the label set `I`. -/
noncomputable def minCut [Fintype V] [DecidableEq V] [DecidableEq L] (F : Finset (Sym2 V))
    (w : Sym2 V → ℝ) (c : V → Option L) (I : Finset L) : ℝ :=
  ((univ : Finset (V → Bool)).filter (fun σ => Respects c I σ)).inf'
    (respects_nonempty c I) (cutWeight F w)

section basics

variable [Fintype V] [DecidableEq V] [DecidableEq L]
variable {F : Finset (Sym2 V)} {w : Sym2 V → ℝ} {c : V → Option L} {I : Finset L}

theorem minCut_le {σ : V → Bool} (h : Respects c I σ) : minCut F w c I ≤ cutWeight F w σ := by
  classical
  exact Finset.inf'_le _ (by simp [h])

theorem exists_opt (F : Finset (Sym2 V)) (w : Sym2 V → ℝ) (c : V → Option L) (I : Finset L) :
    ∃ σ, Respects c I σ ∧ cutWeight F w σ = minCut F w c I := by
  classical
  obtain ⟨σ, hσ, h⟩ := Finset.exists_mem_eq_inf' (respects_nonempty c I) (cutWeight F w)
  exact ⟨σ, by simpa using hσ, h.symm⟩

theorem le_minCut {a : ℝ} (h : ∀ σ, Respects c I σ → a ≤ cutWeight F w σ) :
    a ≤ minCut F w c I := by
  obtain ⟨σ, hσ, e⟩ := exists_opt F w c I
  exact e ▸ h σ hσ

theorem cutWeight_nonneg (hw : ∀ e ∈ F, 0 ≤ w e) (σ : V → Bool) : 0 ≤ cutWeight F w σ :=
  Finset.sum_nonneg fun e he => mul_nonneg (Nat.cast_nonneg _) (hw e he)

theorem minCut_nonneg (hw : ∀ e ∈ F, 0 ≤ w e) : 0 ≤ minCut F w c I :=
  le_minCut fun σ _ => cutWeight_nonneg hw σ

theorem cutWeight_union {F₁ F₂ : Finset (Sym2 V)} (h : Disjoint F₁ F₂) (σ : V → Bool) :
    cutWeight (F₁ ∪ F₂) w σ = cutWeight F₁ w σ + cutWeight F₂ w σ :=
  Finset.sum_union h

theorem cutWeight_mono {F₁ : Finset (Sym2 V)} (h : F₁ ⊆ F) (hw : ∀ e ∈ F, 0 ≤ w e)
    (σ : V → Bool) : cutWeight F₁ w σ ≤ cutWeight F w σ :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun e he _ => mul_nonneg (Nat.cast_nonneg _) (hw e he)

theorem crossN_congr {σ τ : V → Bool} {e : Sym2 V} (h : ∀ x ∈ e, σ x = τ x) :
    crossN σ e = crossN τ e := by
  induction e using Sym2.ind with
  | _ x y => simp [h x (Sym2.mem_mk_left x y), h y (Sym2.mem_mk_right x y)]

theorem cutWeight_congr {σ τ : V → Bool} (h : ∀ e ∈ F, ∀ x ∈ e, σ x = τ x) :
    cutWeight F w σ = cutWeight F w τ :=
  Finset.sum_congr rfl fun e he => by rw [crossN_congr (h e he)]

/-- Edge-by-edge comparison of two families of cuts. -/
theorem sum_cutWeight_le {ι κ : Type*} [Fintype ι] [Fintype κ] (σ : ι → V → Bool)
    (τ : κ → V → Bool) (hw : ∀ e ∈ F, 0 ≤ w e)
    (h : ∀ x y, s(x, y) ∈ F → ∑ j, xr (τ j x) (τ j y) ≤ ∑ i, xr (σ i x) (σ i y)) :
    ∑ j, cutWeight F w (τ j) ≤ ∑ i, cutWeight F w (σ i) := by
  unfold cutWeight
  rw [Finset.sum_comm, Finset.sum_comm (s := univ)]
  refine Finset.sum_le_sum fun e he => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hw e he)
  induction e using Sym2.ind with
  | _ x y =>
    have := h x y he
    simp only [crossN_mk]
    exact_mod_cast this

theorem cutWeight_add_le {σ₁ σ₂ τ₁ τ₂ : V → Bool} (hw : ∀ e ∈ F, 0 ≤ w e)
    (h : ∀ x y, s(x, y) ∈ F →
      xr (τ₁ x) (τ₁ y) + xr (τ₂ x) (τ₂ y) ≤ xr (σ₁ x) (σ₁ y) + xr (σ₂ x) (σ₂ y)) :
    cutWeight F w τ₁ + cutWeight F w τ₂ ≤ cutWeight F w σ₁ + cutWeight F w σ₂ := by
  have := sum_cutWeight_le (F := F) (w := w) ![σ₁, σ₂] ![τ₁, τ₂] hw
    (by intro x y hxy; simpa [Fin.sum_univ_two] using h x y hxy)
  simpa [Fin.sum_univ_two] using this

theorem cutWeight_le_add {σ₁ σ₂ τ : V → Bool} (hw : ∀ e ∈ F, 0 ≤ w e)
    (h : ∀ x y, s(x, y) ∈ F → xr (τ x) (τ y) ≤ xr (σ₁ x) (σ₁ y) + xr (σ₂ x) (σ₂ y)) :
    cutWeight F w τ ≤ cutWeight F w σ₁ + cutWeight F w σ₂ := by
  have := sum_cutWeight_le (F := F) (w := w) ![σ₁, σ₂] ![τ] hw
    (by intro x y hxy; simpa [Fin.sum_univ_two] using h x y hxy)
  simpa [Fin.sum_univ_two] using this

theorem cutWeight_le_of_edgewise {σ τ : V → Bool} (hw : ∀ e ∈ F, 0 ≤ w e)
    (h : ∀ x y, s(x, y) ∈ F → xr (τ x) (τ y) ≤ xr (σ x) (σ y)) :
    cutWeight F w τ ≤ cutWeight F w σ := by
  have := sum_cutWeight_le (F := F) (w := w) ![σ] ![τ] hw
    (by intro x y hxy; simpa using h x y hxy)
  simpa using this

/-- **Proof by contraction.**  If `f` maps bitstrings indexed by the left-hand terms to
bitstrings indexed by the right-hand terms, sends the occurrence vector of every label on the
left to its occurrence vector on the right, and does not increase Hamming distance, then the
inequality `∑ right ≤ ∑ left` holds for the min-cut function of every weighted graph with
arbitrary (repeated) terminals. -/
theorem contraction {ι κ : Type*} [Fintype ι] [Fintype κ] (Ls : ι → Finset L)
    (Rs : κ → Finset L) (f : (ι → Bool) → κ → Bool)
    (hb : ∀ l j, f (fun i => decide (l ∈ Ls i)) j = decide (l ∈ Rs j))
    (hc : ∀ x y : ι → Bool, ∑ j, xr (f x j) (f y j) ≤ ∑ i, xr (x i) (y i))
    (F : Finset (Sym2 V)) (w : Sym2 V → ℝ) (hw : ∀ e ∈ F, 0 ≤ w e) (c : V → Option L) :
    ∑ j, minCut F w c (Rs j) ≤ ∑ i, minCut F w c (Ls i) := by
  choose σ hσ heq using fun i => exists_opt F w c (Ls i)
  let τ : κ → V → Bool := fun j v => f (fun i => σ i v) j
  have hτ : ∀ j, Respects c (Rs j) (τ j) := by
    intro j v l hv
    have : (fun i => σ i v) = fun i => decide (l ∈ Ls i) := funext fun i => hσ i v l hv
    simp only [τ, this, hb]
  calc ∑ j, minCut F w c (Rs j) ≤ ∑ j, cutWeight F w (τ j) :=
        Finset.sum_le_sum fun j _ => minCut_le (hτ j)
    _ ≤ ∑ i, cutWeight F w (σ i) :=
        sum_cutWeight_le σ τ hw fun x y _ => hc (fun i => σ i x) (fun i => σ i y)
    _ = ∑ i, minCut F w c (Ls i) := Finset.sum_congr rfl fun i _ => heq i

/-- A vertex is touched by `F` if it is an endpoint of an edge of `F`. -/
def Touches (F : Finset (Sym2 V)) (v : V) : Prop := ∃ e ∈ F, v ∈ e

/-- Additivity of the min-cut function when two edge sets only share coloured vertices. -/
theorem minCut_union {F₁ F₂ : Finset (Sym2 V)} (hd : Disjoint F₁ F₂)
    (hsh : ∀ v, Touches F₁ v → Touches F₂ v → c v ≠ none) (I : Finset L) :
    minCut (F₁ ∪ F₂) w c I = minCut F₁ w c I + minCut F₂ w c I := by
  classical
  apply le_antisymm
  · obtain ⟨σ₁, h₁, e₁⟩ := exists_opt F₁ w c I
    obtain ⟨σ₂, h₂, e₂⟩ := exists_opt F₂ w c I
    let σ : V → Bool := fun v => if Touches F₁ v then σ₁ v else σ₂ v
    have hσ : Respects c I σ := by
      intro v l hv
      by_cases ht : Touches F₁ v
      · simp only [σ, ht, ite_true]; exact h₁ v l hv
      · simp only [σ, ht, ite_false]; exact h₂ v l hv
    have c₁ : cutWeight F₁ w σ = cutWeight F₁ w σ₁ :=
      cutWeight_congr fun e he x hx => by
        have : Touches F₁ x := ⟨e, he, hx⟩
        simp [σ, this]
    have c₂ : cutWeight F₂ w σ = cutWeight F₂ w σ₂ :=
      cutWeight_congr fun e he x hx => by
        by_cases ht : Touches F₁ x
        · have hcx := hsh x ht ⟨e, he, hx⟩
          obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 hcx
          simp only [σ, ht, ite_true]
          rw [h₁ x l hl, h₂ x l hl]
        · simp [σ, ht]
    calc minCut (F₁ ∪ F₂) w c I ≤ cutWeight (F₁ ∪ F₂) w σ := minCut_le hσ
      _ = _ := by rw [cutWeight_union hd, c₁, c₂, e₁, e₂]
  · obtain ⟨σ, h, e⟩ := exists_opt (F₁ ∪ F₂) w c I
    rw [← e, cutWeight_union hd]
    exact add_le_add (minCut_le h) (minCut_le h)

/-- The min-cut function only depends on the colours of touched vertices. -/
theorem minCut_congr_colour {c' : V → Option L} (h : ∀ v, Touches F v → c' v = c v)
    (I : Finset L) : minCut F w c' I = minCut F w c I := by
  classical
  have key : ∀ c₁ c₂ : V → Option L, (∀ v, Touches F v → c₁ v = c₂ v) →
      minCut F w c₁ I ≤ minCut F w c₂ I := by
    intro c₁ c₂ h12
    obtain ⟨σ, hσ, e⟩ := exists_opt F w c₂ I
    let τ : V → Bool := fun v =>
      if Touches F v then σ v else (c₁ v).elim false (fun l => decide (l ∈ I))
    have hτ : Respects c₁ I τ := by
      intro v l hv
      by_cases ht : Touches F v
      · simp only [τ, ht, ite_true]; exact hσ v l (by rw [← h12 v ht]; exact hv)
      · simp [τ, ht, hv]
    have : cutWeight F w τ = cutWeight F w σ :=
      cutWeight_congr fun e he x hx => by
        have : Touches F x := ⟨e, he, hx⟩
        simp [τ, this]
    rw [← e, ← this]
    exact minCut_le hτ
  exact le_antisymm (key _ _ h) (key _ _ fun v hv => (h v hv).symm)

end basics

end Ray111
