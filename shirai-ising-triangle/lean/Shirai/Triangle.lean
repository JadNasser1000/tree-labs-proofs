module

public import Shirai.Edge01
public import Mathlib.Analysis.Complex.Exponential
import all Shirai.Edge01
import all Shirai.HeatBath
import all Shirai.Dynamics
import all Shirai.EdgeDerivative
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
namespace Shirai
open Set

/-- Rotating the site order 0,1,2 to 1,2,0 sends the labeled bonds (a,b,c) to (c,a,b). -/
def rotateBonds (j : Bonds) : Bonds := ⟨j.c, j.a, j.b⟩

private theorem rotate_row (j : Bonds) (u : Site → ℝ) (i : Site) :
    lazyRow (rotateBonds j) (fun k => u (next k)) i = lazyRow j u (next i) := by
  cases i <;> rfl

private theorem rotate_power (j : Bonds) (t : ℕ) :
    (lazyRow (rotateBonds j))^[t] (fun _ => 1) =
      fun i => (lazyRow j)^[t] (fun _ => 1) (next i) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext i
    simp only [Function.iterate_succ_apply', ih, rotate_row]

theorem meanPlus_rotate {j : Bonds} (hj : j.ferro) (t : ℕ) (i : Site) :
    meanPlus j t i = meanPlus (rotateBonds j) t (prev i) := by
  have hr : (rotateBonds j).ferro := ⟨hj.2.2, hj.1, hj.2.1⟩
  have hprev : next (prev i) = i := by cases i <;> rfl
  unfold meanPlus
  rw [allPlus_expectation_eq_lazy hj, allPlus_expectation_eq_lazy hr, rotate_power]
  simp only [hprev]

theorem allPlus_mean_monotone_edge12 {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (t : ℕ) (i : Site) :
    MonotoneOn (fun c => meanPlus ⟨a, b, c⟩ t i) (Ici 1) := by
  intro x hx y hy hxy
  have hjx : (Bonds.mk a b x).ferro := ⟨ha, hb, hx⟩
  have hjy : (Bonds.mk a b y).ferro := ⟨ha, hb, hy⟩
  change meanPlus ⟨a, b, x⟩ t i ≤ meanPlus ⟨a, b, y⟩ t i
  rw [meanPlus_rotate hjx, meanPlus_rotate hjy]
  exact allPlus_mean_monotone_edge01 ha hb t (prev i) hx hy hxy

theorem allPlus_mean_monotone_edge02 {a c : ℝ} (ha : 1 ≤ a) (hc : 1 ≤ c) (t : ℕ) (i : Site) :
    MonotoneOn (fun b => meanPlus ⟨a, b, c⟩ t i) (Ici 1) := by
  intro x hx y hy hxy
  have hjx : (Bonds.mk a x c).ferro := ⟨ha, hx, hc⟩
  have hjy : (Bonds.mk a y c).ferro := ⟨ha, hy, hc⟩
  change meanPlus ⟨a, x, c⟩ t i ≤ meanPlus ⟨a, y, c⟩ t i
  rw [meanPlus_rotate hjx, meanPlus_rotate hjy]
  exact allPlus_mean_monotone_edge12 hc ha t (prev i) hx hy hxy

inductive Edge where
  | e01 | e02 | e12
  deriving DecidableEq

def setBond (j : Bonds) (e : Edge) (x : ℝ) : Bonds :=
  match e with
  | .e01 => ⟨x, j.b, j.c⟩
  | .e02 => ⟨j.a, x, j.c⟩
  | .e12 => ⟨j.a, j.b, x⟩

theorem allPlus_mean_monotone_each_edge {j : Bonds} (hj : j.ferro) (e : Edge) (t : ℕ) (i : Site) :
    MonotoneOn (fun x => meanPlus (setBond j e x) t i) (Ici 1) := by
  cases e with
  | e01 => exact allPlus_mean_monotone_edge01 hj.2.1 hj.2.2 t i
  | e02 => exact allPlus_mean_monotone_edge02 hj.1 hj.2.2 t i
  | e12 => exact allPlus_mean_monotone_edge12 hj.1 hj.2.1 t i

/-- The edge parameters in the heat bath for finite, real Ising couplings. -/
noncomputable def isingBonds (J : Edge → ℝ) : Bonds :=
  ⟨Real.exp (2 * J .e01), Real.exp (2 * J .e02), Real.exp (2 * J .e12)⟩

private theorem edgeWeight_exp (J : ℝ) (l p : Bool) :
    edgeWeight (Real.exp (2 * J)) l p = Real.exp (J * (1 + spinValue l * spinValue p)) := by
  cases l <;> cases p <;> norm_num [edgeWeight, spinValue, mul_comm J 2]

/-- The common factor cancels upon normalization over the two proposed spins. -/
theorem weight_eq_gibbs (J K : ℝ) (l r p : Bool) :
    weight (Real.exp (2 * J)) (Real.exp (2 * K)) l r p =
      Real.exp (J + K) * Real.exp (spinValue p * (J * spinValue l + K * spinValue r)) := by
  simp only [weight, edgeWeight_exp, ← Real.exp_add]
  congr 1
  ring

/-- Normalized proposal probability in the eight-state kernel, in original Gibbs variables. -/
theorem proposal_probability_eq_gibbs (J K : ℝ) (l r p : Bool) :
    let w := weight (Real.exp (2 * J)) (Real.exp (2 * K)) l r
    let g := fun q => Real.exp (spinValue q * (J * spinValue l + K * spinValue r))
    w p / (w true + w false) = g p / (g true + g false) := by
  dsimp only
  rw [weight_eq_gibbs, weight_eq_gibbs, weight_eq_gibbs, ← mul_add,
    mul_div_mul_left _ _ (Real.exp_ne_zero _)]

/-- On the zero-field Ising triangle, increasing one finite nonnegative coupling with the
other two fixed increases the all-plus expected spin weakly at every site and update time. -/
theorem ising_triangle_magnetization {J K : Edge → ℝ} (hJ : ∀ e, 0 ≤ J e)
    (e : Edge) (hrise : J e ≤ K e) (hfixed : ∀ f, f ≠ e → K f = J f) (t : ℕ) (i : Site) :
    (∑ τ : State, law (isingBonds J) allPlus t τ * spin i τ) ≤
      ∑ τ : State, law (isingBonds K) allPlus t τ * spin i τ := by
  have positive (f : Edge) := Real.one_le_exp (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hJ f))
  have hj : (isingBonds J).ferro := ⟨positive .e01, positive .e02, positive .e12⟩
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrise (by norm_num : (0:ℝ) ≤ 2))
  have h := allPlus_mean_monotone_each_edge hj e t i (positive e) ((positive e).trans he) he
  have start : setBond (isingBonds J) e (Real.exp (2 * J e)) = isingBonds J := by cases e <;> rfl
  have finish : setBond (isingBonds J) e (Real.exp (2 * K e)) = isingBonds K := by
    cases e <;> simp (disch := decide) [setBond, isingBonds, hfixed]
  change meanPlus (setBond (isingBonds J) e _) t i ≤ meanPlus (setBond (isingBonds J) e _) t i at h
  rw [start, finish] at h
  exact h

end Shirai
