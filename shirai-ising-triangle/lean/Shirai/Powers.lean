module

public import Shirai.Dynamics
import all Shirai.Dynamics
import all Shirai.HeatBath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section
namespace Shirai

/-- The three unoriented two-cycles, and the two orientations of the full triangle. -/
noncomputable def cycleA (j : Bonds) : ℝ :=
  qNext j .zero * qPrev j .one + qNext j .one * qPrev j .two + qNext j .two * qPrev j .zero

noncomputable def cycleB (j : Bonds) : ℝ :=
  qNext j .zero * qNext j .one * qNext j .two + qPrev j .zero * qPrev j .one * qPrev j .two

/-- Direct coordinate proof of the characteristic identity Q³=AQ+BI. -/
theorem q_cubic (j : Bonds) (u : Site → ℝ) (i : Site) :
    qRow j (qRow j (qRow j u)) i = cycleA j * qRow j u i + cycleB j * u i := by
  cases i <;> simp only [qRow, cycleA, cycleB, next, prev] <;> ring

/-- An identity for all real bond parameters, including a neighborhood of every physical point. -/
theorem q_power_recurrence (j : Bonds) (n : ℕ) (u : Site → ℝ) (i : Site) :
    (qRow j)^[n+3] u i = cycleA j * (qRow j)^[n+1] u i + cycleB j * (qRow j)^[n] u i := by
  simpa only [Function.iterate_succ_apply'] using q_cubic j ((qRow j)^[n] u) i

private theorem forward_ge_one {j : Bonds} (hj : j.ferro) (i : Site) : 1 ≤ j.forward i := by
  obtain ⟨ha,hb,hc⟩ := hj
  cases i <;> assumption

private theorem coeff_nonneg {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) : 0 ≤ coeff x y := by
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hsq : 0 ≤ x ^ 2 - 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) hx0]
  exact div_nonneg (mul_nonneg hy0 hsq)
    (mul_nonneg (add_nonneg hx0 hy0) (add_nonneg (mul_nonneg hx0 hy0) zero_le_one))

private theorem next_nonneg {j : Bonds} (hj : j.ferro) (i : Site) : 0 ≤ qNext j i :=
  coeff_nonneg (forward_ge_one hj i) (forward_ge_one hj (prev i))

private theorem prev_nonneg {j : Bonds} (hj : j.ferro) (i : Site) : 0 ≤ qPrev j i :=
  coeff_nonneg (forward_ge_one hj (prev i)) (forward_ge_one hj i)

theorem cycle_coefficients_nonneg {j : Bonds} (hj : j.ferro) : 0 ≤ cycleA j ∧ 0 ≤ cycleB j := by
  constructor
  · exact add_nonneg (add_nonneg (mul_nonneg (next_nonneg hj _) (prev_nonneg hj _))
      (mul_nonneg (next_nonneg hj _) (prev_nonneg hj _))) (mul_nonneg (next_nonneg hj _) (prev_nonneg hj _))
  · exact add_nonneg (mul_nonneg (mul_nonneg (next_nonneg hj _) (next_nonneg hj _)) (next_nonneg hj _))
      (mul_nonneg (mul_nonneg (prev_nonneg hj _) (prev_nonneg hj _)) (prev_nonneg hj _))

private theorem row_mono {j : Bonds} (hj : j.ferro) {u v : Site → ℝ}
    (h : ∀ k, u k ≤ v k) (i : Site) : qRow j u i ≤ qRow j v i :=
  add_le_add (mul_le_mul_of_nonneg_left (h (next i)) (next_nonneg hj i))
    (mul_le_mul_of_nonneg_left (h (prev i)) (prev_nonneg hj i))

/-- The retained fraction at a site, expressed in the two incident parameters. -/
theorem row_sum {j : Bonds} (hj : j.ferro) (i : Site) :
    qRow j (fun _ => 1) i =
      (j.forward i * j.forward (prev i) - 1) / (j.forward i * j.forward (prev i) + 1) := by
  let x := j.forward i
  let y := j.forward (prev i)
  have hx : 0 < x := forward_pos hj i
  have hy : 0 < y := forward_pos hj (prev i)
  have hp := mul_pos hx hy
  have hs : x+y ≠ 0 := ne_of_gt (add_pos hx hy)
  have hs' : y+x ≠ 0 := ne_of_gt (add_pos hy hx)
  have hp' : x*y+1 ≠ 0 := by linarith
  have hp'' : y*x+1 ≠ 0 := by rw [mul_comm y x]; exact hp'
  change coeff x y * 1 + coeff y x * 1 = (x*y-1)/(x*y+1)
  simp only [coeff, mul_one]
  field_simp [hs, hs', hp', hp'']
  ring

/-- The minimum of the three actual row sums; no coupling is sorted or differentiated. -/
noncomputable def rowFloor (j : Bonds) : ℝ :=
  min (qRow j (fun _ => 1) .zero) (min (qRow j (fun _ => 1) .one) (qRow j (fun _ => 1) .two))

private theorem floor_le_row (j : Bonds) (i : Site) : rowFloor j ≤ qRow j (fun _ => 1) i := by
  cases i
  · exact min_le_left _ _
  · exact le_trans (min_le_right _ _) (min_le_left _ _)
  · exact le_trans (min_le_right _ _) (min_le_right _ _)

theorem rowFloor_nonneg {j : Bonds} (hj : j.ferro) : 0 ≤ rowFloor j := by
  have h (i : Site) : 0 ≤ qRow j (fun _ => 1) i := by
    simpa only [qRow, mul_one] using add_nonneg (next_nonneg hj i) (prev_nonneg hj i)
  exact le_min (h _) (le_min (h _) (h _))

private theorem row_le_one {j : Bonds} (hj : j.ferro) (i : Site) : qRow j (fun _ => 1) i ≤ 1 := by
  rw [row_sum hj i]
  have hp := mul_pos (forward_pos hj i) (forward_pos hj (prev i))
  apply (div_le_iff₀ (by linarith)).2
  linarith

/-- An undivided lag window, valid even for components equal to zero. -/
theorem q_power_window {j : Bonds} (hj : j.ferro) (n : ℕ) (i : Site) :
    0 ≤ (qRow j)^[n] (fun _ => 1) i ∧
    rowFloor j * (qRow j)^[n] (fun _ => 1) i ≤ (qRow j)^[n+1] (fun _ => 1) i ∧
    (qRow j)^[n+1] (fun _ => 1) i ≤ (qRow j)^[n] (fun _ => 1) i := by
  induction n generalizing i with
  | zero => simpa only [Nat.zero_add, Function.iterate_zero, Function.iterate_one, id_eq, mul_one] using
      And.intro (zero_le_one : (0:ℝ) ≤ 1) (And.intro (floor_le_row j i) (row_le_one hj i))
  | succ n ih =>
    let u := (qRow j)^[n] (fun _ => 1)
    let v := (qRow j)^[n+1] (fun _ => 1)
    have hlo := row_mono hj (u := fun k => rowFloor j * u k) (v := v) (fun k => (ih k).2.1) i
    have hhi := row_mono hj (u := v) (v := u) (fun k => (ih k).2.2) i
    have hscale : qRow j (fun k => rowFloor j * u k) i = rowFloor j * qRow j u i := by
      simp only [qRow]; ring
    rw [hscale] at hlo
    have hv : v i = qRow j u i :=
      congrFun (Function.iterate_succ_apply' (qRow j) n (fun _ => 1)) i
    have hn : 0 ≤ qRow j u i :=
      add_nonneg (mul_nonneg (next_nonneg hj _) (ih _).1) (mul_nonneg (prev_nonneg hj _) (ih _).1)
    change 0 ≤ v i ∧ rowFloor j * v i ≤ _ ∧ _ ≤ v i
    rw [Function.iterate_succ_apply' (qRow j) (n+1), hv]
    exact ⟨hn, hlo, hhi⟩

end Shirai
