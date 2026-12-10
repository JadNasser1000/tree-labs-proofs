module
public import BellCutoff.Coordinates
public import BellCutoff.Ties
@[expose] public section
namespace BellCutoff.Saturation
noncomputable section
variable {S Y : Type*} [Fintype Y] [DecidableEq Y]

/-- Values of a Bell expression on a deterministic Alice and Bob strategy. -/
def eval (g : S → ℝ) (h : Y → S → ℝ) (s : S) (b : Y → Bool) :=
  g s + ∑ y, if b y then h y s else 0

def best (ell : Y → S → ℝ) (s : S) (y : Y) := decide (ell y s < 0)

/-- A potentially independent vanishing expression must vanish on the tie
of each individual coefficient: the two Bob bits on that tie saturate the
same inequality and yield identical scores. -/
theorem tie_zero (ell h : Y → S → ℝ) (g : S → ℝ)
    (atBest : ∀ s, eval g h s (best ell s) = 0)
    (atSwitch : ∀ s y, ell y s = 0 →
      eval g h s (Function.update (best ell s) y true) = 0)
    (s : S) (y : Y) (tie : ell y s = 0) : h y s = 0 := by
  let v (i : Y) (b : Bool) : ℝ := if b then h i s else 0
  have d := change_one v (Function.update (best ell s) y true) (best ell s) y
    (fun _ he => Function.update_of_ne he _ _)
  have a := atBest s
  have b := atSwitch s y tie
  unfold eval at a b
  change g s + additiveValue v (best ell s) = 0 at a
  change g s + additiveValue v (Function.update (best ell s) y true) = 0 at b
  simp only [Function.update_self] at d
  have both : v y true - v y (best ell s y) = h y s := by simp [v,best,tie]
  rw [both] at d
  linarith

/-- Absence of nontrivial annihilating expressions after deleting a setting.
The two rigidity hypotheses are exactly the separate tie and multiplier
problems for a facet construction. All tests here concern deterministic
responses and real-valued functions. -/
theorem deletion_annihilator (ell h : Y → S → ℝ) (g : S → ℝ) (d : Y)
    (atBest : ∀ s, eval g h s (best ell s) = 0)
    (atSwitch : ∀ s y, ell y s = 0 → eval g h s (Function.update (best ell s) y true) = 0)
    (omits : ∀ s, h d s = 0) (nonzero : ∃ s, ell d s ≠ 0)
    (ties : ∀ y, (∀ s, ell y s = 0 → h y s = 0) → ∃ c : ℝ, ∀ s, h y s = c * ell y s)
    (coupling : ∀ c : Y → ℝ, (∀ s, g s + ∑ y, c y * min (ell y s) 0 = 0) →
      ∀ i j, c i = c j) :
    (∀ s, g s = 0) ∧ ∀ y s, h y s = 0 := by
  classical
  choose c hc using fun y => ties y (fun s => tie_zero ell h g atBest atSwitch s y)
  have hg (s) : g s + ∑ y, c y * min (ell y s) 0 = 0 := by
    apply Eq.trans _ (atBest s)
    unfold eval
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    by_cases z : ell y s < 0
    · simp [best,z, min_eq_left z.le,hc]
    · simp [best,z, min_eq_right (le_of_not_gt z)]
  obtain ⟨s,hs⟩ := nonzero
  have hd : c d = 0 := by
    have eq := hc d s
    rw [omits] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_right hs
  have cz (y) : c y = 0 := (coupling c hg y d).trans hd
  exact ⟨fun s => by simpa [cz] using hg s, fun y s => by simp [hc,cz]⟩

end
end BellCutoff.Saturation
