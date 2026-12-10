import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace Treelabs.Nagumo
open Metric Set
set_option maxHeartbeats 1600000
def weight (n : Nat) : ℝ := 1 / (((n:ℝ)+1)*((n:ℝ)+2))
theorem weight_pos (n : Nat) : 0 < weight n := by unfold weight; positivity

theorem weight_sum (n : Nat) :
    ∑ k ∈ Finset.range n, weight k = 1 - 1/((n:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    push_cast
    unfold weight
    field_simp
    ring

theorem weight_step (n : Nat) : weight n ≤ 3 * weight (n+1) := by
  unfold weight
  push_cast
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem weight_pair (i j : Nat) :
    weight i * weight j ≤ 4 * weight (i+j) * (weight i + weight j) := by
  unfold weight
  push_cast
  field_simp
  nlinarith [sq_nonneg ((i:ℝ)-(j:ℝ)),sq_nonneg (i:ℝ),sq_nonneg (j:ℝ),
    Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) j]

theorem weight_convolution (n : Nat) :
    ∑ k ∈ Finset.range (n+1), weight k * weight (n-k) ≤ 8 * weight n := by
  have href : ∑ k ∈ Finset.range (n+1), weight (n-k) =
      ∑ k ∈ Finset.range (n+1), weight k := by
    simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect weight (n+1)
  calc
    _ ≤ ∑ k ∈ Finset.range (n+1), 4 * weight n * (weight k + weight (n-k)) := by
      apply Finset.sum_le_sum
      intro k hk
      have h := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      simpa only [Nat.add_sub_of_le h] using weight_pair k (n-k)
    _ = 4 * weight n * (2*(1-1/(((n+1:Nat):ℝ)+1))) := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,href,weight_sum]; ring
    _ ≤ _ := by
      have h : 0 ≤ 1/(((n+1:Nat):ℝ)+1) := by positivity
      nlinarith [mul_nonneg (weight_pos n).le h]

abbrev Point := Fin 2 → ℂ
abbrev Field := Point → ℂ
def axis (i : Fin 2) : Point := Pi.single i 1
def delta (R : ℝ) (z : Point) := R - ‖z‖
def Bound (R : ℝ) (p : Nat) (A : ℝ) (f : Field) : Prop :=
  ∀ z, ‖z‖ < R → ‖f z‖ * (delta R z)^p ≤ A
def Hol (R : ℝ) (f : Field) : Prop := AnalyticOnNhd ℂ f (ball 0 R)
def D (i : Fin 2) (f : Field) (z : Point) := fderiv ℂ f z (axis i)

private theorem axis_norm (i : Fin 2) : ‖axis i‖ = 1 := by
  simp [axis,Pi.norm_single]

/-- The angular derivative consumes one power of the distance to the chart
boundary; the loss in the order p is linear. The estimate uses Cauchy's
integral inequality on the complex coordinate line through z. -/
theorem directional_bound (R A : ℝ) (p : Nat) (v : Point) (hv : ‖v‖ = 1) (f : Field)
    (hf : Hol R f) (ha : 0 ≤ A) (h : Bound R p A f) :
    Bound R (p+1) (2*Real.exp 1*((p:ℝ)+1)*A) (fun z => fderiv ℂ f z v) := by
  intro z hz
  let d := delta R z
  have hd : 0 < d := sub_pos.mpr hz
  let r := d / ((p:ℝ)+2)
  have hr : 0 < r := div_pos hd (by positivity)
  have hrlt : r < d := by
    apply (div_lt_iff₀ (by positivity : 0 < (p:ℝ)+2)).2
    nlinarith [mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) p)]
  let L : ℂ → Point := fun w => z + w • v
  have hL (w : ℂ) : ‖L w‖ ≤ ‖z‖ + ‖w‖ := by
    simpa only [L,norm_smul,hv,mul_one] using norm_add_le z (w • v)
  have hmaps (w : ℂ) (hw : ‖w‖ ≤ r) : ‖L w‖ < R := by
    have hb := hL w
    dsimp [d,delta] at hrlt
    linarith
  have hline (w : ℂ) : HasDerivAt L v w := by
    simpa [L] using ((hasDerivAt_id w).smul_const v).const_add z
  have oncl : DifferentiableOn ℂ (f ∘ L) (closedBall 0 r) := by
    intro w hw
    have hh := hmaps w (by simpa using hw)
    exact (((hf _ (by simpa using hh)).differentiableAt).comp w
      (hline w).differentiableAt).differentiableWithinAt
  have cauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) hr
    (oncl.diffContOnCl_ball (by rfl)) (C := A/(d-r)^p) (by
      intro w hw
      have hn : ‖w‖ = r := by simpa using hw
      have hw' := hmaps w hn.le
      have hdel : d-r ≤ delta R (L w) := by
        have hh := hL w
        dsimp [d,delta]; linarith
      apply (le_div_iff₀ (pow_pos (sub_pos.mpr hrlt) _)).2
      exact (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sub_nonneg.mpr hrlt.le) hdel _) (norm_nonneg _)).trans (h _ hw'))
  have hdz : deriv (f ∘ L) 0 = fderiv ℂ f z v := by
    have hdiff := (hf z (by simpa using hz)).differentiableAt
    exact (hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline 0) (by simp [L])).deriv
  rw [hdz] at cauchy
  have hratio : d/(d-r) = 1+((p:ℝ)+1)⁻¹ := by
    apply (div_eq_iff (sub_pos.mpr hrlt).ne').2
    dsimp [r]
    field_simp; ring
  have hpow : (d/(d-r))^p ≤ Real.exp 1 := by
    rw [hratio]
    apply le_trans _ (Real.one_add_inv_pow_le_exp (n := p+1))
    push_cast
    rw [pow_succ]
    exact le_mul_of_one_le_right (by positivity) (by
      have hn : 0 ≤ ((p:ℝ)+1)⁻¹ := by positivity
      linarith)
  have halg : A/(d-r)^p/r*d^(p+1) = A*((p:ℝ)+2)*(d/(d-r))^p := by
    rw [div_pow,pow_succ]
    dsimp only [r]; field_simp
  change ‖fderiv ℂ f z v‖*d^(p+1) ≤ _
  calc
    _ ≤ A/(d-r)^p/r*d^(p+1) := mul_le_mul_of_nonneg_right cauchy (by positivity)
    _ = _ := halg
    _ ≤ A*((p:ℝ)+2)*Real.exp 1 := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg ha (Real.exp_pos 1).le) (Nat.cast_nonneg (α := ℝ) p)]

theorem derivative_bound (R A : ℝ) (p : Nat) (i : Fin 2) (f : Field)
    (hf : Hol R f) (ha : 0 ≤ A) (h : Bound R p A f) :
    Bound R (p+1) (2*Real.exp 1*((p:ℝ)+1)*A) (D i f) :=
  directional_bound R A p (axis i) (axis_norm i) f hf ha h

end Treelabs.Nagumo
