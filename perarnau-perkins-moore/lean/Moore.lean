module
public import Moore.Counts
public import Moore.Examples
public import Moore.Cycles
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section
namespace Moore

noncomputable def independentCount (r : Incidence) := Nat.card {S : Set Vertex // IndependentSet r S}

theorem residue_singer : independentCount singer ≡ 8 [MOD 13] := by
  rw [independentCount, ← Nat.card_congr (setEquiv singer)]
  exact (count_modEq singer).trans (singer_fixed ▸ (by decide : 255 ≡ 8 [MOD 13]))

theorem residue_hughes : independentCount hughes ≡ 6 [MOD 13] := by
  rw [independentCount, ← Nat.card_congr (setEquiv hughes)]
  exact (count_modEq hughes).trans (hughes_fixed ▸ (by decide : 279 ≡ 6 [MOD 13]))

/-- Two degree-ten, girth-six Moore graphs with the same order. One has
strictly more independent vertex subsets than the other. Thus not every
even-girth Moore graph can maximize the normalized independent-set count. -/
theorem counterexample : ∃ r s : Incidence, MooreTenSix r ∧ MooreTenSix s ∧
    independentCount r < independentCount s := by
  have h : independentCount singer ≠ independentCount hughes := by
    unfold independentCount
    rw [← Nat.card_congr (setEquiv singer), ← Nat.card_congr (setEquiv hughes)]
    exact counts_differ
  obtain h | h := lt_or_gt_of_ne h
  · exact ⟨singer,hughes,singer_moore,hughes_moore,h⟩
  · exact ⟨hughes,singer,hughes_moore,singer_moore,h⟩

theorem independentCount_pos (r : Incidence) : 0 < independentCount r := by
  let _ : Nonempty {S : Set Vertex // IndependentSet r S} :=
    ⟨⟨∅, fun _ _ _ hp => hp.elim⟩⟩
  exact Nat.card_pos

/-- Strict reversal in the normalization of Perarnau and Perkins. Both
graphs have a simple cycle of length six and none of any shorter length. -/
theorem perarnau_perkins_counterexample : ∃ r s : Incidence,
    MooreTenSix r ∧ MooreTenSix s ∧
    (HasCycle r 6 ∧ ∀ n < 6, ¬ HasCycle r n) ∧
    (HasCycle s 6 ∧ ∀ n < 6, ¬ HasCycle s n) ∧
    Real.log (independentCount r) / (Nat.card Vertex) <
      Real.log (independentCount s) / (Nat.card Vertex) := by
  obtain ⟨r,s,hr,hs,h⟩ := counterexample
  refine ⟨r,s,hr,hs,girth_six hr,girth_six hs,?_⟩
  have hpos : 0 < (independentCount r : ℝ) := by exact_mod_cast independentCount_pos r
  have hlt : (independentCount r : ℝ) < independentCount s := by exact_mod_cast h
  have hv : Nat.card Vertex = 182 := hr.order
  rw [hv]
  exact div_lt_div_of_pos_right (Real.strictMonoOn_log hpos (hpos.trans hlt) hlt) (by norm_num)

#print axioms perarnau_perkins_counterexample
#print axioms counterexample
#print axioms residue_singer
#print axioms residue_hughes
end Moore
