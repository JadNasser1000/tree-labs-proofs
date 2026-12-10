module

public import RingObstruction.Ray207

/-!
# Six labels: the ring profile has a tree realization

`no_tree_ring` needs `n ≥ 7`. This file shows that the bound is sharp: the minimum-cut function
of the unit six-label ring (`ring6`: a 6-cycle with one pendant terminal per vertex, all weights 1)
is realized, up to the factor 2, by a weighted tree (`tree6`).

The tree has a centre joined to three arms by edges of weight 2. Arm `j` (`j = 0, 1, 2`) carries a
leaf of label `2j` with weight 2 and leaves of labels `2j + 1` and `2j - 1` with weight 1.

Method. A side `U` that respects a colouring is a set of uncoloured vertices together with the
terminals whose label is in `Q` (`respects_eq`), so the least cut is the least of finitely many
values (`isLeast_minCutN`). The two minima are compared for all 64 label sets by kernel
evaluation (`decide +kernel`).
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace RingObs

open Finset

/-- `ℕ`-valued version of `cut`. -/
def cutN {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℕ) (U : Finset V) : ℕ :=
  ∑ a, ∑ b, if a ∈ U ∧ b ∉ U ∧ G.Adj a b then w s(a, b) else 0

theorem cut_natCast {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : Sym2 V → ℕ) (U : Finset V) :
    cut G (fun e => (w e : ℝ)) U = (cutN G w U : ℝ) := by
  unfold cut cutN
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]

section general

variable {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]

/-- The uncoloured vertices. -/
def bulkSet (col : V → Option L) : Finset V := univ.filter fun v => col v = none

/-- The terminals whose label lies in `Q`. -/
def termSet (col : V → Option L) (Q : Finset L) : Finset V :=
  univ.filter fun v => ∃ k ∈ Q, col v = some k

/-- A side that respects the colouring is its uncoloured part plus the terminals of `Q`. -/
theorem respects_eq (col : V → Option L) (Q : Finset L) (U : Finset V)
    (hU : ∀ v k, col v = some k → (v ∈ U ↔ k ∈ Q)) :
    U = U.filter (fun v => col v = none) ∪ termSet col Q := by
  ext v
  simp only [termSet, mem_union, mem_filter, mem_univ, true_and]
  cases h : col v with
  | none => simp
  | some k => simp [hU v k h]

/-- The least cut over sides made of uncoloured vertices plus the terminals of `Q`. -/
def minCutN (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℕ) (col : V → Option L)
    (Q : Finset L) : ℕ :=
  ((bulkSet col).powerset.image fun B => cutN G w (B ∪ termSet col Q)).min'
    ⟨_, mem_image_of_mem _ (empty_mem_powerset _)⟩

/-- `minCutN` is the minimum cut over all sides that respect the colouring. -/
theorem isLeast_minCutN (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℕ)
    (col : V → Option L) (Q : Finset L) :
    IsLeast {x | ∃ U : Finset V, (∀ v k, col v = some k → (v ∈ U ↔ k ∈ Q)) ∧
      x = cut G (fun e => (w e : ℝ)) U} (minCutN G w col Q : ℝ) := by
  have hmem := min'_mem ((bulkSet col).powerset.image fun B => cutN G w (B ∪ termSet col Q))
    ⟨_, mem_image_of_mem _ (empty_mem_powerset _)⟩
  obtain ⟨B, hB, he⟩ := mem_image.mp hmem
  constructor
  · refine ⟨B ∪ termSet col Q, ?_, ?_⟩
    · intro v k hk
      have hvB : v ∉ B := fun h => by
        have := mem_powerset.mp hB h
        simp [bulkSet, hk] at this
      simp [termSet, hvB, hk]
    · exact ((cut_natCast G w _).trans (congrArg (Nat.cast : ℕ → ℝ) he)).symm
  · rintro x ⟨U, hU, rfl⟩
    have hsub : U.filter (fun v => col v = none) ⊆ bulkSet col := fun v hv => by
      simp only [bulkSet, mem_filter, mem_univ, true_and] at hv ⊢
      exact hv.2
    have hle : minCutN G w col Q ≤
        cutN G w (U.filter (fun v => col v = none) ∪ termSet col Q) :=
      min'_le _ _ (mem_image_of_mem _ (mem_powerset.mpr hsub))
    have hle' : minCutN G w col Q ≤ cutN G w U :=
      hle.trans (congrArg (cutN G w) (respects_eq col Q U hU).symm).le
    calc (minCutN G w col Q : ℝ) ≤ (cutN G w U : ℝ) := by exact_mod_cast hle'
      _ = cut G (fun e => (w e : ℝ)) U := (cut_natCast G w U).symm

end general

/-- Adjacency read off a list of edges `(a, b, weight)` on vertex numbers. -/
def listAdj (E : List (ℕ × ℕ × ℕ)) (a b : ℕ) : Bool :=
  E.any fun e => (e.1 == a && e.2.1 == b) || (e.1 == b && e.2.1 == a)

/-- Weight read off a list of edges (`0` off the list). -/
def listWt (E : List (ℕ × ℕ × ℕ)) (a b : ℕ) : ℕ :=
  ((E.find? fun e => (e.1 == a && e.2.1 == b) || (e.1 == b && e.2.1 == a)).map
    fun e => e.2.2).getD 0

/-! ### The tree -/

/-- Centre `0`; arms `1, 2, 3`; leaves `4 + 3j, 5 + 3j, 6 + 3j` on arm `1 + j`. -/
def treeE : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 2), (0, 2, 2), (0, 3, 2), (1, 4, 2), (1, 5, 1), (1, 6, 1),
   (2, 7, 2), (2, 8, 1), (2, 9, 1), (3, 10, 2), (3, 11, 1), (3, 12, 1)]

/-- The tree: `a ~ b` iff `a ≠ b` and `(a, b)` or `(b, a)` is listed in `treeE`. -/
def tree6 : SimpleGraph (Fin 13) := SimpleGraph.fromRel fun a b => listAdj treeE a b = true

instance : DecidableRel tree6.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ (listAdj treeE a b = true ∨ listAdj treeE b a = true)))

theorem treeWt_symm : ∀ a b : Fin 13, listWt treeE a b = listWt treeE b a := by decide +kernel

/-- Tree weights: 2 on the three centre edges and the even-label leaves, 1 on the others. -/
def treeW : Sym2 (Fin 13) → ℕ := Sym2.lift ⟨fun a b => listWt treeE a b, treeWt_symm⟩

/-- Leaf labels: arm `j` carries `2j`, `2j + 1`, `2j - 1`. -/
def treeCol (v : Fin 13) : Option (ZMod 6) :=
  match v.val with
  | 4 => some 0 | 5 => some 1 | 6 => some 5
  | 7 => some 2 | 8 => some 3 | 9 => some 1
  | 10 => some 4 | 11 => some 5 | 12 => some 3
  | _ => none

/-- The vertex one step closer to the centre. -/
def treePar (v : Fin 13) : Fin 13 :=
  if v.val < 4 then 0 else ⟨(v.val - 4) / 3 + 1, by have := v.isLt; omega⟩

theorem tree6_reach_cases : ∀ v : Fin 13,
    v = 0 ∨ tree6.Adj 0 v ∨ (tree6.Adj 0 (treePar v) ∧ tree6.Adj (treePar v) v) := by
  decide +kernel

theorem tree6_isTree : tree6.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hr : ∀ v : Fin 13, tree6.Reachable 0 v := by
    intro v
    rcases tree6_reach_cases v with h | h | ⟨h1, h2⟩
    · subst h
      exact SimpleGraph.Reachable.refl _
    · exact h.reachable
    · exact h1.reachable.trans h2.reachable
  refine ⟨SimpleGraph.Connected.mk (fun u w => (hr u).symm.trans (hr w)), ?_⟩
  · have he : Fintype.card tree6.edgeSet = 12 := by
      rw [← SimpleGraph.edgeFinset_card]
      decide +kernel
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, he, Fintype.card_fin]

/-! ### The six-label ring -/

/-- Cycle `0 - 1 - ⋯ - 5 - 0`, and terminal `6 + i` attached to `i`. -/
def ringE : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 1), (1, 2, 1), (2, 3, 1), (3, 4, 1), (4, 5, 1), (0, 5, 1),
   (0, 6, 1), (1, 7, 1), (2, 8, 1), (3, 9, 1), (4, 10, 1), (5, 11, 1)]

/-- The unit six-label ring: `a ~ b` iff `a ≠ b` and `(a, b)` or `(b, a)` is listed in `ringE`. -/
def ring6 : SimpleGraph (Fin 12) := SimpleGraph.fromRel fun a b => listAdj ringE a b = true

instance : DecidableRel ring6.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ (listAdj ringE a b = true ∨ listAdj ringE b a = true)))

/-- All ring weights are 1. -/
def ringW : Sym2 (Fin 12) → ℕ := fun _ => 1

/-- Terminal `6 + i` has label `i`; cycle vertices are uncoloured. -/
def ringCol (v : Fin 12) : Option (ZMod 6) :=
  if 6 ≤ v.val then some ((v.val - 6 : ℕ) : ZMod 6) else none

/-! ### Comparison -/

/-- The label set whose members are the bits of `k` that are on. -/
def qOf (k : ℕ) : Finset (ZMod 6) := univ.filter fun i => k.testBit i.val

theorem exists_qOf : ∀ Q : Finset (ZMod 6), ∃ k, k < 64 ∧ qOf k = Q := by decide +kernel

/-! One kernel evaluation per label set keeps each computation small. -/

theorem cmp0 : minCutN tree6 treeW treeCol (qOf 0) =
    2 * minCutN ring6 ringW ringCol (qOf 0) := by decide +kernel

theorem cmp1 : minCutN tree6 treeW treeCol (qOf 1) =
    2 * minCutN ring6 ringW ringCol (qOf 1) := by decide +kernel

theorem cmp2 : minCutN tree6 treeW treeCol (qOf 2) =
    2 * minCutN ring6 ringW ringCol (qOf 2) := by decide +kernel

theorem cmp3 : minCutN tree6 treeW treeCol (qOf 3) =
    2 * minCutN ring6 ringW ringCol (qOf 3) := by decide +kernel

theorem cmp4 : minCutN tree6 treeW treeCol (qOf 4) =
    2 * minCutN ring6 ringW ringCol (qOf 4) := by decide +kernel

theorem cmp5 : minCutN tree6 treeW treeCol (qOf 5) =
    2 * minCutN ring6 ringW ringCol (qOf 5) := by decide +kernel

theorem cmp6 : minCutN tree6 treeW treeCol (qOf 6) =
    2 * minCutN ring6 ringW ringCol (qOf 6) := by decide +kernel

theorem cmp7 : minCutN tree6 treeW treeCol (qOf 7) =
    2 * minCutN ring6 ringW ringCol (qOf 7) := by decide +kernel

theorem cmp8 : minCutN tree6 treeW treeCol (qOf 8) =
    2 * minCutN ring6 ringW ringCol (qOf 8) := by decide +kernel

theorem cmp9 : minCutN tree6 treeW treeCol (qOf 9) =
    2 * minCutN ring6 ringW ringCol (qOf 9) := by decide +kernel

theorem cmp10 : minCutN tree6 treeW treeCol (qOf 10) =
    2 * minCutN ring6 ringW ringCol (qOf 10) := by decide +kernel

theorem cmp11 : minCutN tree6 treeW treeCol (qOf 11) =
    2 * minCutN ring6 ringW ringCol (qOf 11) := by decide +kernel

theorem cmp12 : minCutN tree6 treeW treeCol (qOf 12) =
    2 * minCutN ring6 ringW ringCol (qOf 12) := by decide +kernel

theorem cmp13 : minCutN tree6 treeW treeCol (qOf 13) =
    2 * minCutN ring6 ringW ringCol (qOf 13) := by decide +kernel

theorem cmp14 : minCutN tree6 treeW treeCol (qOf 14) =
    2 * minCutN ring6 ringW ringCol (qOf 14) := by decide +kernel

theorem cmp15 : minCutN tree6 treeW treeCol (qOf 15) =
    2 * minCutN ring6 ringW ringCol (qOf 15) := by decide +kernel

theorem cmp16 : minCutN tree6 treeW treeCol (qOf 16) =
    2 * minCutN ring6 ringW ringCol (qOf 16) := by decide +kernel

theorem cmp17 : minCutN tree6 treeW treeCol (qOf 17) =
    2 * minCutN ring6 ringW ringCol (qOf 17) := by decide +kernel

theorem cmp18 : minCutN tree6 treeW treeCol (qOf 18) =
    2 * minCutN ring6 ringW ringCol (qOf 18) := by decide +kernel

theorem cmp19 : minCutN tree6 treeW treeCol (qOf 19) =
    2 * minCutN ring6 ringW ringCol (qOf 19) := by decide +kernel

theorem cmp20 : minCutN tree6 treeW treeCol (qOf 20) =
    2 * minCutN ring6 ringW ringCol (qOf 20) := by decide +kernel

theorem cmp21 : minCutN tree6 treeW treeCol (qOf 21) =
    2 * minCutN ring6 ringW ringCol (qOf 21) := by decide +kernel

theorem cmp22 : minCutN tree6 treeW treeCol (qOf 22) =
    2 * minCutN ring6 ringW ringCol (qOf 22) := by decide +kernel

theorem cmp23 : minCutN tree6 treeW treeCol (qOf 23) =
    2 * minCutN ring6 ringW ringCol (qOf 23) := by decide +kernel

theorem cmp24 : minCutN tree6 treeW treeCol (qOf 24) =
    2 * minCutN ring6 ringW ringCol (qOf 24) := by decide +kernel

theorem cmp25 : minCutN tree6 treeW treeCol (qOf 25) =
    2 * minCutN ring6 ringW ringCol (qOf 25) := by decide +kernel

theorem cmp26 : minCutN tree6 treeW treeCol (qOf 26) =
    2 * minCutN ring6 ringW ringCol (qOf 26) := by decide +kernel

theorem cmp27 : minCutN tree6 treeW treeCol (qOf 27) =
    2 * minCutN ring6 ringW ringCol (qOf 27) := by decide +kernel

theorem cmp28 : minCutN tree6 treeW treeCol (qOf 28) =
    2 * minCutN ring6 ringW ringCol (qOf 28) := by decide +kernel

theorem cmp29 : minCutN tree6 treeW treeCol (qOf 29) =
    2 * minCutN ring6 ringW ringCol (qOf 29) := by decide +kernel

theorem cmp30 : minCutN tree6 treeW treeCol (qOf 30) =
    2 * minCutN ring6 ringW ringCol (qOf 30) := by decide +kernel

theorem cmp31 : minCutN tree6 treeW treeCol (qOf 31) =
    2 * minCutN ring6 ringW ringCol (qOf 31) := by decide +kernel

theorem cmp32 : minCutN tree6 treeW treeCol (qOf 32) =
    2 * minCutN ring6 ringW ringCol (qOf 32) := by decide +kernel

theorem cmp33 : minCutN tree6 treeW treeCol (qOf 33) =
    2 * minCutN ring6 ringW ringCol (qOf 33) := by decide +kernel

theorem cmp34 : minCutN tree6 treeW treeCol (qOf 34) =
    2 * minCutN ring6 ringW ringCol (qOf 34) := by decide +kernel

theorem cmp35 : minCutN tree6 treeW treeCol (qOf 35) =
    2 * minCutN ring6 ringW ringCol (qOf 35) := by decide +kernel

theorem cmp36 : minCutN tree6 treeW treeCol (qOf 36) =
    2 * minCutN ring6 ringW ringCol (qOf 36) := by decide +kernel

theorem cmp37 : minCutN tree6 treeW treeCol (qOf 37) =
    2 * minCutN ring6 ringW ringCol (qOf 37) := by decide +kernel

theorem cmp38 : minCutN tree6 treeW treeCol (qOf 38) =
    2 * minCutN ring6 ringW ringCol (qOf 38) := by decide +kernel

theorem cmp39 : minCutN tree6 treeW treeCol (qOf 39) =
    2 * minCutN ring6 ringW ringCol (qOf 39) := by decide +kernel

theorem cmp40 : minCutN tree6 treeW treeCol (qOf 40) =
    2 * minCutN ring6 ringW ringCol (qOf 40) := by decide +kernel

theorem cmp41 : minCutN tree6 treeW treeCol (qOf 41) =
    2 * minCutN ring6 ringW ringCol (qOf 41) := by decide +kernel

theorem cmp42 : minCutN tree6 treeW treeCol (qOf 42) =
    2 * minCutN ring6 ringW ringCol (qOf 42) := by decide +kernel

theorem cmp43 : minCutN tree6 treeW treeCol (qOf 43) =
    2 * minCutN ring6 ringW ringCol (qOf 43) := by decide +kernel

theorem cmp44 : minCutN tree6 treeW treeCol (qOf 44) =
    2 * minCutN ring6 ringW ringCol (qOf 44) := by decide +kernel

theorem cmp45 : minCutN tree6 treeW treeCol (qOf 45) =
    2 * minCutN ring6 ringW ringCol (qOf 45) := by decide +kernel

theorem cmp46 : minCutN tree6 treeW treeCol (qOf 46) =
    2 * minCutN ring6 ringW ringCol (qOf 46) := by decide +kernel

theorem cmp47 : minCutN tree6 treeW treeCol (qOf 47) =
    2 * minCutN ring6 ringW ringCol (qOf 47) := by decide +kernel

theorem cmp48 : minCutN tree6 treeW treeCol (qOf 48) =
    2 * minCutN ring6 ringW ringCol (qOf 48) := by decide +kernel

theorem cmp49 : minCutN tree6 treeW treeCol (qOf 49) =
    2 * minCutN ring6 ringW ringCol (qOf 49) := by decide +kernel

theorem cmp50 : minCutN tree6 treeW treeCol (qOf 50) =
    2 * minCutN ring6 ringW ringCol (qOf 50) := by decide +kernel

theorem cmp51 : minCutN tree6 treeW treeCol (qOf 51) =
    2 * minCutN ring6 ringW ringCol (qOf 51) := by decide +kernel

theorem cmp52 : minCutN tree6 treeW treeCol (qOf 52) =
    2 * minCutN ring6 ringW ringCol (qOf 52) := by decide +kernel

theorem cmp53 : minCutN tree6 treeW treeCol (qOf 53) =
    2 * minCutN ring6 ringW ringCol (qOf 53) := by decide +kernel

theorem cmp54 : minCutN tree6 treeW treeCol (qOf 54) =
    2 * minCutN ring6 ringW ringCol (qOf 54) := by decide +kernel

theorem cmp55 : minCutN tree6 treeW treeCol (qOf 55) =
    2 * minCutN ring6 ringW ringCol (qOf 55) := by decide +kernel

theorem cmp56 : minCutN tree6 treeW treeCol (qOf 56) =
    2 * minCutN ring6 ringW ringCol (qOf 56) := by decide +kernel

theorem cmp57 : minCutN tree6 treeW treeCol (qOf 57) =
    2 * minCutN ring6 ringW ringCol (qOf 57) := by decide +kernel

theorem cmp58 : minCutN tree6 treeW treeCol (qOf 58) =
    2 * minCutN ring6 ringW ringCol (qOf 58) := by decide +kernel

theorem cmp59 : minCutN tree6 treeW treeCol (qOf 59) =
    2 * minCutN ring6 ringW ringCol (qOf 59) := by decide +kernel

theorem cmp60 : minCutN tree6 treeW treeCol (qOf 60) =
    2 * minCutN ring6 ringW ringCol (qOf 60) := by decide +kernel

theorem cmp61 : minCutN tree6 treeW treeCol (qOf 61) =
    2 * minCutN ring6 ringW ringCol (qOf 61) := by decide +kernel

theorem cmp62 : minCutN tree6 treeW treeCol (qOf 62) =
    2 * minCutN ring6 ringW ringCol (qOf 62) := by decide +kernel

theorem cmp63 : minCutN tree6 treeW treeCol (qOf 63) =
    2 * minCutN ring6 ringW ringCol (qOf 63) := by decide +kernel

theorem tree_eq_two_ring_qOf : ∀ k, k < 64 →
    minCutN tree6 treeW treeCol (qOf k) = 2 * minCutN ring6 ringW ringCol (qOf k) := by
  intro k hk
  interval_cases k
  exacts [cmp0, cmp1, cmp2, cmp3, cmp4, cmp5, cmp6, cmp7, cmp8, cmp9, cmp10, cmp11, cmp12, cmp13, cmp14, cmp15, cmp16, cmp17, cmp18, cmp19, cmp20, cmp21, cmp22, cmp23, cmp24, cmp25, cmp26, cmp27, cmp28, cmp29, cmp30, cmp31, cmp32, cmp33, cmp34, cmp35, cmp36, cmp37, cmp38, cmp39, cmp40, cmp41, cmp42, cmp43, cmp44, cmp45, cmp46, cmp47, cmp48, cmp49, cmp50, cmp51, cmp52, cmp53, cmp54, cmp55, cmp56, cmp57, cmp58, cmp59, cmp60, cmp61, cmp62, cmp63]

/-- For every label set the tree's least cut is twice the ring's. -/
theorem tree_eq_two_ring : ∀ Q : Finset (ZMod 6),
    minCutN tree6 treeW treeCol Q = 2 * minCutN ring6 ringW ringCol Q := by
  intro Q
  obtain ⟨k, hk, rfl⟩ := exists_qOf Q
  exact tree_eq_two_ring_qOf k hk

/-- **Six labels work.** `tree6` is a tree, and for every label set `Q` its minimum cut is twice
the minimum cut of the unit six-label ring `ring6`. So the six-label ring profile has a
weighted-tree realization, and the hypothesis `7 ≤ n` of `no_tree_ring` cannot be lowered to 6. -/
theorem six_label_ring_tree : tree6.IsTree ∧ ∀ Q : Finset (ZMod 6),
    IsLeast {x | ∃ U : Finset (Fin 13), (∀ v k, treeCol v = some k → (v ∈ U ↔ k ∈ Q)) ∧
      x = cut tree6 (fun e => (treeW e : ℝ)) U} (2 * (minCutN ring6 ringW ringCol Q : ℝ)) ∧
    IsLeast {x | ∃ U : Finset (Fin 12), (∀ v k, ringCol v = some k → (v ∈ U ↔ k ∈ Q)) ∧
      x = cut ring6 (fun e => (ringW e : ℝ)) U} (minCutN ring6 ringW ringCol Q : ℝ) := by
  refine ⟨tree6_isTree, fun Q => ⟨?_, isLeast_minCutN ring6 ringW ringCol Q⟩⟩
  have h := isLeast_minCutN tree6 treeW treeCol Q
  have h2 : (minCutN tree6 treeW treeCol Q : ℝ) = 2 * (minCutN ring6 ringW ringCol Q : ℝ) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) (tree_eq_two_ring Q)
  rw [← h2]
  exact h

end RingObs
