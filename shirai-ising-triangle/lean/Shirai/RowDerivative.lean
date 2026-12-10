module

public import Shirai.EdgeDerivative
import all Shirai.EdgeDerivative
import all Shirai.Powers
import all Shirai.HeatBath
import all Shirai.Dynamics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
namespace Shirai
open Filter Topology

noncomputable def rowFrac (p : ℝ) : ℝ := (p - 1) / (p + 1)
noncomputable def incidentProduct (b c : ℝ) (i : Site) (t : ℝ) :=
  (along b c t).forward i * (along b c t).forward (prev i)
noncomputable def productSlope (b c a : ℝ) (i : Site) : ℝ :=
  ((incidentJet b c a i).times (incidentJet b c a (prev i))).slope

private theorem positive_row_frac {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    coeff x y + coeff y x = rowFrac (x * y) := by
  have hxy := mul_pos hx hy
  have hs : x + y ≠ 0 := ne_of_gt (add_pos hx hy)
  have hs' : y + x ≠ 0 := ne_of_gt (add_pos hy hx)
  have hp : x * y + 1 ≠ 0 := by linarith
  have hp' : y * x + 1 ≠ 0 := by rw [mul_comm y x]; exact hp
  unfold coeff rowFrac
  field_simp [hs, hs', hp, hp']
  ring

private theorem power_one_positive {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (i : Site) :
    power01 b c 1 i a = rowFrac (incidentProduct b c i a) := by
  simpa only [power01, Function.iterate_one, qRow, qNext, qPrev, mul_one, incidentProduct] using
    positive_row_frac (incident_pos ha hb hc i) (incident_pos ha hb hc (prev i))

private theorem rowFrac_hasDerivAt {p : ℝ} (hp : 0 < p) :
    HasDerivAt rowFrac (2 / (p + 1)^2) p := by
  have id' : HasDerivAt (fun z : ℝ => z) 1 p := hasDerivAt_id p
  have one := hasDerivAt_const p (1 : ℝ)
  have h := (id'.sub one).div (id'.add one) (show p + 1 ≠ 0 by linarith)
  apply h.congr_deriv
  change ( (1 - 0) * (p + 1) - (p - 1) * (1 + 0) ) / (p + 1)^2 = _
  ring

theorem power01_zero_hasDerivAt (b c a : ℝ) (i : Site) : HasDerivAt (power01 b c 0 i) 0 a :=
  hasDerivAt_const a 1

theorem power01_one_hasDerivAt {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (i : Site) :
    HasDerivAt (power01 b c 1 i) ((2 / (incidentProduct b c i a + 1)^2) * productSlope b c a i) a := by
  have hP : HasDerivAt (incidentProduct b c i) (productSlope b c a i) a :=
    ((incident_tracks b c a i).mul' (incident_tracks b c a (prev i))).2
  have hp : 0 < incidentProduct b c i a := mul_pos (incident_pos ha hb hc i) (incident_pos ha hb hc (prev i))
  apply ((rowFrac_hasDerivAt hp).comp a hP).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ha] with t ht
  exact power_one_positive ht hb hc i

theorem power01_one_deriv_nonneg {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (i : Site) :
    0 ≤ deriv (power01 b c 1 i) a := by
  rw [(power01_one_hasDerivAt ha hb hc i).deriv]
  apply mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _))
  cases i <;> simp [productSlope, incidentJet, Jet.times, Jet.fixed, prev, hb.le, hc.le]

/-- The edge 01 is opposite site 2. Its two coefficients are constant along the slice. -/
theorem opposite_second_deriv {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    deriv (power01 b c 2 .two) a = coeff b c * deriv (power01 b c 1 .zero) a +
      coeff c b * deriv (power01 b c 1 .one) a := by
  have h (i : Site) := (power01_one_hasDerivAt ha hb hc i).differentiableAt.hasDerivAt
  have h0 := (hasDerivAt_const a (coeff b c)).mul (h .zero)
  have h1 := (hasDerivAt_const a (coeff c b)).mul (h .one)
  have e : power01 b c 2 .two = (fun _ => coeff b c) * power01 b c 1 .zero +
      (fun _ => coeff c b) * power01 b c 1 .one := by
    funext t
    rfl
  rw [e,(h0.add h1).deriv]
  simp

theorem opposite_second_nonneg {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    0 ≤ deriv (power01 b c 2 .two) a := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have hc' : 0 < c := by linarith
  rw [opposite_second_deriv ha' hb' hc']
  exact add_nonneg (mul_nonneg (coeff_nonneg hb hc) (power01_one_deriv_nonneg ha' hb' hc' _))
    (mul_nonneg (coeff_nonneg hc hb) (power01_one_deriv_nonneg ha' hb' hc' _))

/-- The opposite-site base certificate with the original squared clearing factor.
The right side is visibly nonnegative on b, c ≥ 1. -/
theorem opposite_second_cleared {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ((b + c) * (b * c + 1) * (a * b + 1) * (a * c + 1))^2 * deriv (power01 b c 2 .two) a =
      2 * b * c * ((b + c) * (b * c + 1)) * ((b^2 - 1) * (a * c + 1)^2 + (c^2 - 1) * (a * b + 1)^2) := by
  rw [opposite_second_deriv ha hb hc, (power01_one_hasDerivAt ha hb hc .zero).deriv,
    (power01_one_hasDerivAt ha hb hc .one).deriv]
  simp only [coeff, productSlope, incidentProduct, along, Bonds.forward, prev, incidentJet,
    Jet.times, Jet.fixed, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add]
  rw [mul_comm c a, mul_comm c b, add_comm c b]
  have hd := ne_of_gt (add_pos hb hc)
  have h₁ := ne_of_gt (add_pos (mul_pos hb hc) zero_lt_one)
  have h₂ := ne_of_gt (add_pos (mul_pos ha hb) zero_lt_one)
  have h₃ := ne_of_gt (add_pos (mul_pos ha hc) zero_lt_one)
  field_simp [hd, h₁, h₂, h₃]

private theorem frac_mono {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u ≤ v) :
    rowFrac u ≤ rowFrac v := by
  unfold rowFrac
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith

private theorem frac_min {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    min (rowFrac u) (rowFrac v) = rowFrac (min u v) := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, min_eq_left (frac_mono hu hv h)]
  · rw [min_eq_right h, min_eq_right (frac_mono hv hu h)]

theorem rowFloor_eq_min_product {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    rowFloor (along b c a) = rowFrac (min (a * b) (min (a * c) (b * c))) := by
  have hj : (along b c a).ferro := ⟨ha, hb, hc⟩
  have h₀ : 0 ≤ a := by linarith
  have h₁ : 0 ≤ b := by linarith
  have h₂ : 0 ≤ c := by linarith
  unfold rowFloor
  rw [row_sum hj .zero, row_sum hj .one, row_sum hj .two]
  change min (rowFrac (a * b)) (min (rowFrac (c * a)) (rowFrac (b * c))) = _
  rw [mul_comm c a, frac_min (mul_nonneg h₀ h₂) (mul_nonneg h₁ h₂),
    frac_min (mul_nonneg h₀ h₁) (le_min (mul_nonneg h₀ h₂) (mul_nonneg h₁ h₂))]

/-- Three choices of largest edge cover all six weak orders and all ties. -/
theorem rowFloor_ordered_cones {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    (a ≤ c → b ≤ c → rowFloor (along b c a) = rowFrac (a * b)) ∧
    (a ≤ b → c ≤ b → rowFloor (along b c a) = rowFrac (a * c)) ∧
    (b ≤ a → c ≤ a → rowFloor (along b c a) = rowFrac (b * c)) := by
  rw [rowFloor_eq_min_product ha hb hc]
  have h₀ : 0 ≤ a := by linarith
  have h₁ : 0 ≤ b := by linarith
  have h₂ : 0 ≤ c := by linarith
  constructor
  · intro hac hbc
    have h1 := mul_le_mul_of_nonneg_left hbc h₀
    have h2 : a * b ≤ b * c := by simpa only [mul_comm c b] using mul_le_mul_of_nonneg_right hac h₁
    rw [min_eq_left (le_min h1 h2)]
  constructor
  · intro hab hcb
    rw [min_eq_left (mul_le_mul_of_nonneg_right hab h₂), min_eq_right (mul_le_mul_of_nonneg_left hcb h₀)]
  · intro hba hca
    have h : b * c ≤ a * b := by simpa only [mul_comm b a] using mul_le_mul_of_nonneg_left hca h₁
    rw [min_eq_right (mul_le_mul_of_nonneg_right hba h₂), min_eq_right h]

end Shirai
