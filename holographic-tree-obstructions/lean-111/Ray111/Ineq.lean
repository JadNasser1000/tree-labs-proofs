module

public import Ray111.Cut
public import Ray111.Ray
public import Mathlib.Tactic.FinCases

/-!
# Entropy inequalities for min-cut functions

Subadditivity, monogamy of mutual information and the five-party cyclic inequality used in the
pinning lemma are all proved for min-cut functions of arbitrary finite weighted graphs with
repeated terminals, by the contraction method (`Ray111.contraction`).
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Ray111

open Finset Label

section general

variable {V : Type*} [Fintype V] [DecidableEq V] {L : Type*} [DecidableEq L]
variable (F : Finset (Sym2 V)) (w : Sym2 V → ℝ) (hw : ∀ e ∈ F, 0 ≤ w e) (c : V → Option L)

theorem crossN_const (b : Bool) (e : Sym2 V) : crossN (fun _ => b) e = 0 := by
  induction e using Sym2.ind with
  | _ x y => simp

theorem cutWeight_const (b : Bool) : cutWeight F w (fun _ => b) = 0 := by
  simp [cutWeight, crossN_const]

include hw in
theorem minCut_empty : minCut F w c ∅ = 0 := by
  refine le_antisymm ?_ (minCut_nonneg hw)
  have := minCut_le (F := F) (w := w) (c := c) (I := ∅) (σ := fun _ => false)
    (by intro v l _; simp)
  rwa [cutWeight_const] at this

include hw in
/-- Subadditivity. -/
theorem subadd (I J : Finset L) :
    minCut F w c (I ∪ J) ≤ minCut F w c I + minCut F w c J := by
  have := contraction ![I, J] ![I ∪ J] (fun x _ => x 0 || x 1)
    (by
      intro l j; fin_cases j
      by_cases h1 : l ∈ I <;> by_cases h2 : l ∈ J <;> simp [h1, h2, Finset.mem_union])
    (by
      intro x y
      simp only [Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton]
      generalize x 0 = a; generalize x 1 = b; generalize y 0 = a'; generalize y 1 = b'
      revert a b a' b'; decide)
    F w hw c
  simpa [Fin.sum_univ_two] using this

include hw in
/-- Subadditivity in purified (difference) form. -/
theorem subadd_diff (I J : Finset L) :
    minCut F w c (I \ J) ≤ minCut F w c I + minCut F w c J := by
  have := contraction ![I, J] ![I \ J] (fun x _ => x 0 && !x 1)
    (by
      intro l j; fin_cases j
      by_cases h1 : l ∈ I <;> by_cases h2 : l ∈ J <;> simp [h1, h2, Finset.mem_sdiff])
    (by
      intro x y
      simp only [Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton]
      generalize x 0 = a; generalize x 1 = b; generalize y 0 = a'; generalize y 1 = b'
      revert a b a' b'; decide)
    F w hw c
  simpa [Fin.sum_univ_two] using this

/-- The contraction map for monogamy of mutual information. -/
def mmiF (x : Fin 3 → Bool) : Fin 4 → Bool :=
  ![x 0 && x 1 && !x 2, x 0 && x 2 && !x 1, x 1 && x 2 && !x 0, x 0 || x 1 || x 2]

include hw in
/-- Monogamy of mutual information for pairwise disjoint label sets. -/
theorem mmi (I J K : Finset L) (hIJ : Disjoint I J) (hIK : Disjoint I K) (hJK : Disjoint J K) :
    minCut F w c I + minCut F w c J + minCut F w c K + minCut F w c (I ∪ J ∪ K) ≤
      minCut F w c (I ∪ J) + minCut F w c (I ∪ K) + minCut F w c (J ∪ K) := by
  have := contraction ![I ∪ J, I ∪ K, J ∪ K] ![I, J, K, I ∪ J ∪ K] mmiF
    (by
      intro l j
      have h1 : l ∈ I → l ∉ J := fun h => Finset.disjoint_left.1 hIJ h
      have h2 : l ∈ I → l ∉ K := fun h => Finset.disjoint_left.1 hIK h
      have h3 : l ∈ J → l ∉ K := fun h => Finset.disjoint_left.1 hJK h
      by_cases hI : l ∈ I <;> by_cases hJ : l ∈ J <;> by_cases hK : l ∈ K <;>
        fin_cases j <;> simp_all [mmiF, Finset.mem_union])
    (by
      intro x y
      simp only [Fin.sum_univ_three, Fin.sum_univ_four, mmiF]
      generalize x 0 = a; generalize x 1 = b; generalize x 2 = d
      generalize y 0 = a'; generalize y 1 = b'; generalize y 2 = d'
      revert a b d a' b' d'; decide)
    F w hw c
  simpa [Fin.sum_univ_three, Fin.sum_univ_four] using this

end general

/-! ### The five-party cyclic inequality -/

/-- Left-hand terms `CDE, CDF, DEF, DFO, EFO`. -/
def cycL : Fin 5 → Finset Label := ![sub 7, sub 11, sub 14, sub 26, sub 28]

/-- Right-hand terms `CD, E, DF, CDEF, FO, DEFO`. -/
def cycR : Fin 6 → Finset Label := ![sub 3, sub 4, sub 10, sub 15, sub 24, sub 30]

/-- The contraction map, as a table: entry `n` (bit `i` of `n` = bit of left term `i`) has
bit `j` equal to the bit of right term `j`.  Found by a backtracking search. -/
def cycTable : List ℕ :=
  [0, 8, 8, 9, 8, 40, 40, 41, 32, 40, 40, 41, 40, 41, 44, 45,
   32, 40, 40, 8, 40, 42, 44, 40, 48, 32, 56, 40, 56, 40, 60, 44]

def cycG (a b c d e : Bool) (j : ℕ) : Bool :=
  (cycTable.getD (a.toNat + 2 * b.toNat + 4 * c.toNat + 8 * d.toNat + 16 * e.toNat) 0).testBit j

def cycF (x : Fin 5 → Bool) (j : Fin 6) : Bool := cycG (x 0) (x 1) (x 2) (x 3) (x 4) j

theorem cycF_boundary :
    ∀ (l : Label) (j : Fin 6), cycF (fun i => decide (l ∈ cycL i)) j = decide (l ∈ cycR j) := by
  decide

/-- Boolean "for all" over `Bool`. -/
def allB (p : Bool → Bool) : Bool := p false && p true

theorem allB_spec {p : Bool → Bool} (h : allB p = true) (b : Bool) : p b = true := by
  cases b <;> simp_all [allB]

/-- The Hamming-contraction check for `cycTable`, over all `32 × 32` pairs of bitstrings. -/
def cycCheck : Bool :=
  allB fun a => allB fun b => allB fun c => allB fun d => allB fun e =>
  allB fun a' => allB fun b' => allB fun c' => allB fun d' => allB fun e' =>
    Nat.ble
      (xr (cycG a b c d e 0) (cycG a' b' c' d' e' 0) + xr (cycG a b c d e 1) (cycG a' b' c' d' e' 1)
        + xr (cycG a b c d e 2) (cycG a' b' c' d' e' 2) + xr (cycG a b c d e 3) (cycG a' b' c' d' e' 3)
        + xr (cycG a b c d e 4) (cycG a' b' c' d' e' 4) + xr (cycG a b c d e 5) (cycG a' b' c' d' e' 5))
      (xr a a' + xr b b' + xr c c' + xr d d' + xr e e')

theorem cycCheck_true : cycCheck = true := by decide

theorem cycF_contract (x y : Fin 5 → Bool) :
    ∑ j, xr (cycF x j) (cycF y j) ≤ ∑ i, xr (x i) (y i) := by
  have h := Nat.le_of_ble_eq_true
    (allB_spec (allB_spec (allB_spec (allB_spec (allB_spec (allB_spec (allB_spec (allB_spec
      (allB_spec (allB_spec cycCheck_true (x 0)) (x 1)) (x 2)) (x 3)) (x 4)) (y 0)) (y 1)) (y 2))
      (y 3)) (y 4))
  rw [Fin.sum_univ_five, Fin.sum_univ_six]
  exact h

/-- **The purified five-party cyclic inequality** (first row of the pinning table), for the
min-cut function of every finite weighted graph with repeated terminals. -/
theorem cyclic_sub {V : Type*} [Fintype V] [DecidableEq V] (F : Finset (Sym2 V))
    (w : Sym2 V → ℝ) (hw : ∀ e ∈ F, 0 ≤ w e) (c : V → Option Label) :
    minCut F w c (sub 3) + minCut F w c (sub 4) + minCut F w c (sub 10) + minCut F w c (sub 15)
        + minCut F w c (sub 24) + minCut F w c (sub 30) ≤
      minCut F w c (sub 7) + minCut F w c (sub 11) + minCut F w c (sub 14) + minCut F w c (sub 26)
        + minCut F w c (sub 28) := by
  have := contraction cycL cycR cycF cycF_boundary cycF_contract F w hw c
  simpa [Fin.sum_univ_five, Fin.sum_univ_six, cycL, cycR] using this

/-- **Layer-1 hypothesis.**  The purified five-party cyclic inequality
`S(CDE) + S(CDF) + S(DEF) + S(DFO) + S(EFO) ≥ S(CD) + S(E) + S(DF) + S(CDEF) + S(FO) + S(DEFO)`
holds for the min-cut function of every finite weighted graph (vertex type `V`, edge set `F`,
nonnegative weights `w`) and every partial colouring `c` of its vertices by the seven labels
(`A` and `B` together play the role of the purifier of the five parties `C, D, E, F, O`). -/
def CyclicFiveValid.{u} : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (F : Finset (Sym2 V)) (w : Sym2 V → ℝ),
    (∀ e ∈ F, 0 ≤ w e) → ∀ c : V → Option Label,
    minCut F w c {C, D} + minCut F w c {E} + minCut F w c {D, Label.F} + minCut F w c {C, D, E, Label.F}
        + minCut F w c {Label.F, O} + minCut F w c {D, E, Label.F, O} ≤
      minCut F w c {C, D, E} + minCut F w c {C, D, Label.F} + minCut F w c {D, E, Label.F}
        + minCut F w c {D, Label.F, O} + minCut F w c {E, Label.F, O}

/-- **Layer 2.** The Layer-1 hypothesis is a theorem. -/
theorem cyclicFiveValid.{u} : CyclicFiveValid.{u} := by
  intro V _ _ F w hw c
  have h := cyclic_sub F w hw c
  have e3 : sub 3 = {C, D} := by decide
  have e4 : sub 4 = {E} := by decide
  have e10 : sub 10 = {D, Label.F} := by decide
  have e15 : sub 15 = {C, D, E, Label.F} := by decide
  have e24 : sub 24 = {Label.F, O} := by decide
  have e30 : sub 30 = {D, E, Label.F, O} := by decide
  have e7 : sub 7 = {C, D, E} := by decide
  have e11 : sub 11 = {C, D, Label.F} := by decide
  have e14 : sub 14 = {D, E, Label.F} := by decide
  have e26 : sub 26 = {D, Label.F, O} := by decide
  have e28 : sub 28 = {E, Label.F, O} := by decide
  rw [e3, e4, e10, e15, e24, e30, e7, e11, e14, e26, e28] at h
  exact h

/-! ### The five-party vector of a coloured weighted graph -/

section zvec

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (F : Finset (Sym2 V)) (w : Sym2 V → ℝ) (hw : ∀ e ∈ F, 0 ≤ w e) (c : V → Option Label)

/-- The five-party vector: min-cut values of the heavy label sets, indexed by masks. -/
noncomputable def zvec (m : ℕ) : ℝ := minCut F w c (sub m)

include hw

theorem zvec_zero : zvec F w c 0 = 0 := by
  unfold zvec; rw [sub_zero]; exact minCut_empty F w hw c

theorem zvec_nonneg (m : ℕ) : 0 ≤ zvec F w c m := minCut_nonneg hw

theorem z_sa (a b : ℕ) : zvec F w c (a ||| b) ≤ zvec F w c a + zvec F w c b := by
  unfold zvec; rw [← sub_union]; exact subadd F w hw c _ _

theorem z_sad (m : ℕ) (hm : m < 32) : zvec F w c (31 - m) ≤ zvec F w c 31 + zvec F w c m := by
  unfold zvec; rw [← sub_compl m hm]; exact subadd_diff F w hw c _ _

theorem z_mmi (a b d : ℕ) (hab : a &&& b = 0) (had : a &&& d = 0) (hbd : b &&& d = 0) :
    zvec F w c a + zvec F w c b + zvec F w c d + zvec F w c (a ||| b ||| d) ≤
      zvec F w c (a ||| b) + zvec F w c (a ||| d) + zvec F w c (b ||| d) := by
  unfold zvec; simp only [← sub_union]
  exact mmi F w hw c _ _ _ (sub_disjoint hab) (sub_disjoint had) (sub_disjoint hbd)

theorem zvec_ineq30 : Ineq30 (zvec F w c) := by
  refine ⟨
    (by have h : zvec F w c 15 ≤ zvec F w c 31 + zvec F w c 16 := z_sad F w hw c 16 (by norm_num)
        linarith),
    (by have h : zvec F w c 23 ≤ zvec F w c 31 + zvec F w c 8 := z_sad F w hw c 8 (by norm_num)
        linarith),
    (by have h : zvec F w c 24 ≤ zvec F w c 8 + zvec F w c 16 := z_sa F w hw c 8 16
        linarith),
    (by have h : zvec F w c 27 ≤ zvec F w c 31 + zvec F w c 4 := z_sad F w hw c 4 (by norm_num)
        linarith),
    (by have h : zvec F w c 20 ≤ zvec F w c 4 + zvec F w c 16 := z_sa F w hw c 4 16
        linarith),
    (by have h : zvec F w c 12 ≤ zvec F w c 4 + zvec F w c 8 := z_sa F w hw c 4 8
        linarith),
    (by have h : zvec F w c 29 ≤ zvec F w c 31 + zvec F w c 2 := z_sad F w hw c 2 (by norm_num)
        linarith),
    (by have h : zvec F w c 18 ≤ zvec F w c 2 + zvec F w c 16 := z_sa F w hw c 2 16
        linarith),
    (by have h : zvec F w c 10 ≤ zvec F w c 2 + zvec F w c 8 := z_sa F w hw c 2 8
        linarith),
    (by have h : zvec F w c 6 ≤ zvec F w c 2 + zvec F w c 4 := z_sa F w hw c 2 4
        linarith),
    (by have h : zvec F w c 30 ≤ zvec F w c 31 + zvec F w c 1 := z_sad F w hw c 1 (by norm_num)
        linarith),
    (by have h : zvec F w c 17 ≤ zvec F w c 1 + zvec F w c 16 := z_sa F w hw c 1 16
        linarith),
    (by have h : zvec F w c 9 ≤ zvec F w c 1 + zvec F w c 8 := z_sa F w hw c 1 8
        linarith),
    (by have h : zvec F w c 5 ≤ zvec F w c 1 + zvec F w c 4 := z_sa F w hw c 1 4
        linarith),
    (by have h : zvec F w c 3 ≤ zvec F w c 1 + zvec F w c 2 := z_sa F w hw c 1 2
        linarith),
    (by have h : zvec F w c 1 + zvec F w c 2 + zvec F w c 16 + zvec F w c 19 ≤ zvec F w c 3 + zvec F w c 17 + zvec F w c 18 :=
          z_mmi F w hw c 1 2 16 rfl rfl rfl
        linarith),
    (by have h : zvec F w c 1 + zvec F w c 4 + zvec F w c 8 + zvec F w c 13 ≤ zvec F w c 5 + zvec F w c 9 + zvec F w c 12 :=
          z_mmi F w hw c 1 4 8 rfl rfl rfl
        linarith),
    (by have h : zvec F w c 1 + zvec F w c 4 + zvec F w c 16 + zvec F w c 21 ≤ zvec F w c 5 + zvec F w c 17 + zvec F w c 20 :=
          z_mmi F w hw c 1 4 16 rfl rfl rfl
        linarith),
    (by have h : zvec F w c 1 + zvec F w c 8 + zvec F w c 16 + zvec F w c 25 ≤ zvec F w c 9 + zvec F w c 17 + zvec F w c 24 :=
          z_mmi F w hw c 1 8 16 rfl rfl rfl
        linarith),
    (by have h : zvec F w c 1 + zvec F w c 8 + zvec F w c 22 + zvec F w c 31 ≤ zvec F w c 9 + zvec F w c 23 + zvec F w c 30 :=
          z_mmi F w hw c 1 8 22 rfl rfl rfl
        linarith),
    (by have h : zvec F w c 1 + zvec F w c 10 + zvec F w c 16 + zvec F w c 27 ≤ zvec F w c 11 + zvec F w c 17 + zvec F w c 26 :=
          z_mmi F w hw c 1 10 16 rfl rfl rfl
        linarith),
    (by have h : zvec F w c 1 + zvec F w c 14 + zvec F w c 16 + zvec F w c 31 ≤ zvec F w c 15 + zvec F w c 17 + zvec F w c 30 :=
          z_mmi F w hw c 1 14 16 rfl rfl rfl
        linarith),
    (by have h : zvec F w c 2 + zvec F w c 4 + zvec F w c 8 + zvec F w c 14 ≤ zvec F w c 6 + zvec F w c 10 + zvec F w c 12 :=
          z_mmi F w hw c 2 4 8 rfl rfl rfl
        linarith),
    (by have h : zvec F w c 2 + zvec F w c 4 + zvec F w c 16 + zvec F w c 22 ≤ zvec F w c 6 + zvec F w c 18 + zvec F w c 20 :=
          z_mmi F w hw c 2 4 16 rfl rfl rfl
        linarith),
    (by have h : zvec F w c 2 + zvec F w c 4 + zvec F w c 24 + zvec F w c 30 ≤ zvec F w c 6 + zvec F w c 26 + zvec F w c 28 :=
          z_mmi F w hw c 2 4 24 rfl rfl rfl
        linarith),
    (by have h : zvec F w c 2 + zvec F w c 4 + zvec F w c 25 + zvec F w c 31 ≤ zvec F w c 6 + zvec F w c 27 + zvec F w c 29 :=
          z_mmi F w hw c 2 4 25 rfl rfl rfl
        linarith),
    (by have h : zvec F w c 2 + zvec F w c 5 + zvec F w c 24 + zvec F w c 31 ≤ zvec F w c 7 + zvec F w c 26 + zvec F w c 29 :=
          z_mmi F w hw c 2 5 24 rfl rfl rfl
        linarith),
    (by have h : zvec F w c 2 + zvec F w c 8 + zvec F w c 21 + zvec F w c 31 ≤ zvec F w c 10 + zvec F w c 23 + zvec F w c 29 :=
          z_mmi F w hw c 2 8 21 rfl rfl rfl
        linarith),
    (by have h : zvec F w c 3 + zvec F w c 4 + zvec F w c 8 + zvec F w c 15 ≤ zvec F w c 7 + zvec F w c 11 + zvec F w c 12 :=
          z_mmi F w hw c 3 4 8 rfl rfl rfl
        linarith),
    (by have h : zvec F w c 4 + zvec F w c 8 + zvec F w c 19 + zvec F w c 31 ≤ zvec F w c 12 + zvec F w c 23 + zvec F w c 27 :=
          z_mmi F w hw c 4 8 19 rfl rfl rfl
        linarith)⟩

theorem zvec_cyclic (hcyc : CyclicFiveValid.{u}) :
    zvec F w c 3 + zvec F w c 4 + zvec F w c 10 + zvec F w c 15 + zvec F w c 24 + zvec F w c 30 ≤
      zvec F w c 7 + zvec F w c 11 + zvec F w c 14 + zvec F w c 26 + zvec F w c 28 := by
  have h := hcyc V F w hw c
  have e3 : sub 3 = {C, D} := by decide
  have e4 : sub 4 = {E} := by decide
  have e10 : sub 10 = {D, Label.F} := by decide
  have e15 : sub 15 = {C, D, E, Label.F} := by decide
  have e24 : sub 24 = {Label.F, O} := by decide
  have e30 : sub 30 = {D, E, Label.F, O} := by decide
  have e7 : sub 7 = {C, D, E} := by decide
  have e11 : sub 11 = {C, D, Label.F} := by decide
  have e14 : sub 14 = {D, E, Label.F} := by decide
  have e26 : sub 26 = {D, Label.F, O} := by decide
  have e28 : sub 28 = {E, Label.F, O} := by decide
  unfold zvec
  rw [e3, e4, e10, e15, e24, e30, e7, e11, e14, e26, e28]
  exact h

/-- **Pinning rigidity (Lemma 1)** for the five-party vector of a coloured weighted graph. -/
theorem pin_rigidity (hcyc : CyclicFiveValid.{u}) (k : ℝ)
    (dom : ∀ m < 32, k * ray m ≤ zvec F w c m)
    (fixed : ∀ m < 32, rayN m ≤ rayN (31 - m) → zvec F w c m = k * ray m) :
    ∀ m < 32, zvec F w c m = k * ray m := by
  have t13 : zvec F w c 13 ≤ zvec F w c 1 + zvec F w c 12 := z_sa F w hw c 1 12
  have t14 : zvec F w c 14 ≤ zvec F w c 2 + zvec F w c 12 := z_sa F w hw c 2 12
  have t19 : zvec F w c 19 ≤ zvec F w c 1 + zvec F w c 18 := z_sa F w hw c 1 18
  have t21 : zvec F w c 21 ≤ zvec F w c 1 + zvec F w c 20 := z_sa F w hw c 1 20
  have t22 : zvec F w c 22 ≤ zvec F w c 2 + zvec F w c 20 := z_sa F w hw c 2 20
  have t25 : zvec F w c 25 ≤ zvec F w c 1 + zvec F w c 24 := z_sa F w hw c 1 24
  have m1 : zvec F w c 1 + zvec F w c 10 + zvec F w c 16 + zvec F w c 27 ≤
      zvec F w c 11 + zvec F w c 17 + zvec F w c 26 := z_mmi F w hw c 1 10 16 rfl rfl rfl
  have m2 : zvec F w c 1 + zvec F w c 14 + zvec F w c 16 + zvec F w c 31 ≤
      zvec F w c 15 + zvec F w c 17 + zvec F w c 30 := z_mmi F w hw c 1 14 16 rfl rfl rfl
  have s1 : zvec F w c 23 ≤ zvec F w c 31 + zvec F w c 8 := z_sad F w hw c 8 (by norm_num)
  have s2 : zvec F w c 29 ≤ zvec F w c 31 + zvec F w c 2 := z_sad F w hw c 2 (by norm_num)
  exact pinRigidity (zvec F w c) k dom fixed t13 t14 t19 t21 t22 t25
    (zvec_cyclic F w hw c hcyc) m1 m2 (by linarith) (by linarith)

end zvec

end Ray111
