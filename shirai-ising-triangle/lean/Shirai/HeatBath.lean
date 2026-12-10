module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

public section

namespace Shirai

inductive Site where
  | zero | one | two
  deriving DecidableEq

abbrev State := Site → Bool

def next : Site → Site
  | .zero => .one
  | .one => .two
  | .two => .zero

def prev : Site → Site
  | .zero => .two
  | .one => .zero
  | .two => .one

/-- The three independent bonds in order 01, 02, 12. -/
structure Bonds where
  a : ℝ
  b : ℝ
  c : ℝ

def Bonds.ferro (j : Bonds) : Prop := 1 ≤ j.a ∧ 1 ≤ j.b ∧ 1 ≤ j.c

def Bonds.forward (j : Bonds) : Site → ℝ
  | .zero => j.a
  | .one => j.c
  | .two => j.b

def spinValue (b : Bool) : ℝ := if b then 1 else -1

def spin (i : Site) (σ : State) : ℝ := spinValue (σ i)

def allPlus : State := fun _ => true

/-- An agreeing edge has relative Gibbs weight exp(2J), a disagreeing edge weight one. -/
noncomputable def edgeWeight (x : ℝ) (neighbor proposal : Bool) : ℝ :=
  if neighbor = proposal then x else 1

noncomputable def weight (x y : ℝ) (left right proposal : Bool) : ℝ :=
  edgeWeight x left proposal * edgeWeight y right proposal

/-- The two possible assignments have their exact normalized conditional weights. -/
noncomputable def sample (j : Bonds) (i : Site) (σ : State) (f : State → ℝ) : ℝ :=
  let w := weight (j.forward i) (j.forward (prev i)) (σ (next i)) (σ (prev i))
  (w true * f (Function.update σ i true) + w false * f (Function.update σ i false)) /
    (w true + w false)

/-- Backward transition operator of one uniform random single-site update. -/
noncomputable def step (j : Bonds) (f : State → ℝ) (σ : State) : ℝ :=
  (sample j .zero σ f + sample j .one σ f + sample j .two σ f) / 3

noncomputable def coeff (x y : ℝ) : ℝ :=
  y * (x ^ 2 - 1) / ((x + y) * (x * y + 1))

private theorem forward_pos {j : Bonds} (hj : j.ferro) (i : Site) : 0 < j.forward i := by
  obtain ⟨ha, hb, hc⟩ := hj
  cases i <;> simp only [Bonds.forward] <;> linarith

private theorem weight_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (l r b : Bool) :
    0 < weight x y l r b := by
  unfold weight edgeWeight
  apply mul_pos <;> split <;> first | assumption | exact zero_lt_one

private theorem conditional_spin {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (l r : Bool) :
    (weight x y l r true * spinValue true + weight x y l r false * spinValue false) /
      (weight x y l r true + weight x y l r false) =
      coeff x y * spinValue l + coeff y x * spinValue r := by
  have hxy := mul_pos hx hy
  have hyx := mul_pos hy hx
  have hs : x + y ≠ 0 := ne_of_gt (add_pos hx hy)
  have hs' : y + x ≠ 0 := ne_of_gt (add_pos hy hx)
  have hp : x * y + 1 ≠ 0 := by linarith
  have hp' : y * x + 1 ≠ 0 := by linarith
  have hp'' : 1 + x * y ≠ 0 := by linarith
  cases l <;> cases r <;> simp [weight, edgeWeight, spinValue, coeff] <;>
    field_simp [hs, hs', hp, hp', hp''] <;> ring

private theorem sample_same {j : Bonds} (hj : j.ferro) (i : Site) (σ : State) :
    sample j i σ (spin i) =
      coeff (j.forward i) (j.forward (prev i)) * spin (next i) σ +
      coeff (j.forward (prev i)) (j.forward i) * spin (prev i) σ := by
  simpa [sample, spin] using conditional_spin (forward_pos hj i) (forward_pos hj (prev i))
    (σ (next i)) (σ (prev i))

private theorem sample_other {j : Bonds} (hj : j.ferro) (i k : Site) (hne : i ≠ k) (σ : State) :
    sample j k σ (spin i) = spin i σ := by
  let w := weight (j.forward k) (j.forward (prev k)) (σ (next k)) (σ (prev k))
  have hw (b : Bool) : 0 < w b := weight_pos (forward_pos hj k) (forward_pos hj (prev k)) _ _ b
  have hsum := ne_of_gt (add_pos (hw true) (hw false))
  change (w true * spin i (Function.update σ k true) + w false * spin i (Function.update σ k false)) /
    (w true + w false) = spin i σ
  simp only [spin, Function.update_of_ne hne]
  rw [← add_mul]
  exact mul_div_cancel_left₀ _ hsum

/-- Pointwise identity on all eight spin configurations for each of the three observables. -/
theorem step_spin {j : Bonds} (hj : j.ferro) (i : Site) (σ : State) :
    step j (spin i) σ =
      (2 * spin i σ + (coeff (j.forward i) (j.forward (prev i)) * spin (next i) σ +
        coeff (j.forward (prev i)) (j.forward i) * spin (prev i) σ)) / 3 := by
  cases i <;> simp (disch := decide) only [step, sample_same hj, sample_other hj] <;> ring

/-- One uniform update from the all-plus state at three zero couplings. -/
theorem zero_bond_clock (i : Site) :
    step ⟨1, 1, 1⟩ (spin i) allPlus = 2 / 3 := by
  have hj : (Bonds.mk 1 1 1).ferro := ⟨le_rfl, le_rfl, le_rfl⟩
  rw [step_spin hj]
  cases i <;> norm_num [next, prev, Bonds.forward, coeff, spin, allPlus, spinValue]

end Shirai
