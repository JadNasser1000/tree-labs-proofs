module
public import BellCutoff.TwoAlice
@[expose] public section
namespace BellCutoff.Grid
variable {L : Type*} [DecidableEq L]
def indicator (p : Prop) [Decidable p] : ℝ := if p then 1 else 0

/-- An additive function on a pair-setting tie rectangle and its exceptional
point is a multiple of the row-indicator minus the column-indicator. -/
theorem pair_ties (i j : L) (u v : Option L → ℝ)
    (rectangle : ∀ a b, a ≠ some i → b ≠ some j → u a + v b = 0)
    (corner : u (some i) + v (some j) = 0) (a b : Option L) :
    u a + v b = (u (some i) - u none) *
      (indicator (a=some i) - indicator (b=some j)) := by
  have hn := rectangle none none (by simp) (by simp)
  by_cases ha : a=some i <;> by_cases hb : b=some j
  · simpa [indicator,ha,hb] using corner
  · have h := rectangle none b (by simp) hb
    rw [ha]; simp [indicator,hb]; linarith
  · have h := rectangle a none ha (by simp)
    rw [hb]; simp [indicator,ha]; linarith
  · simpa [indicator,ha,hb] using rectangle a b ha hb

omit [DecidableEq L] in
theorem star_ties (u v : Option L → ℝ)
    (left : ∀ i, u (some i)+v none=0) (right : ∀ j, u none+v (some j)=0)
    (a b : Option L) : u a+v b = (u none+v none) *
      (1-indicator (a ≠ none)-indicator (b ≠ none)) := by
  cases a with
  | none => cases b with
    | none => simp [indicator]
    | some j => simpa [indicator] using right j
  | some i => cases b with
    | none => simpa [indicator] using left i
    | some j => simp [indicator]; linarith [left i,right j]

def pairMinimum (i j : L) (a b : Option L) : ℝ :=
  if a=some i ∧ b≠some j then -1 else 0
def starMinimum (a b : Option L) : ℝ := if a=none ∧ b=none then -1 else 0

def difference (f : Option L → Option L → ℝ) (i j : L) :=
  f (some i) (some j) - f (some i) none - f none (some j) + f none none

omit [DecidableEq L] in
theorem additive_difference (u v : Option L → ℝ) (i j : L) :
    difference (fun a b => u a+v b) i j = 0 := by unfold difference; ring

theorem minimum_difference (i j k l : L) :
    difference (pairMinimum k l) i j = if i=k ∧ j=l then 1 else 0 := by
  by_cases hi : i=k <;> by_cases hj : j=l <;> simp [difference,pairMinimum,hi,hj]

/-- The four-point test for the full grid. Every pair multiplier equals
the star multiplier whenever the resulting function is additive. -/
theorem multipliers_equal [Fintype L] (c : L → L → ℝ) (star : ℝ)
    (u v : Option L → ℝ) (additive : ∀ a b, u a + v b =
      star*starMinimum a b + ∑ k, ∑ l, c k l * pairMinimum k l a b)
    (i j : L) : c i j = star := by
  classical
  have d := additive_difference u v i j
  unfold difference at d
  simp_rw [additive] at d
  have h : (∑ k, ∑ l, c k l * difference (pairMinimum k l) i j) = c i j := by
    simp [minimum_difference, mul_ite, Finset.sum_ite_irrel, ite_and]
  unfold difference at h
  simp only [mul_add,mul_sub,Finset.sum_sub_distrib,Finset.sum_add_distrib] at h
  simp [starMinimum] at d
  linarith

end BellCutoff.Grid
