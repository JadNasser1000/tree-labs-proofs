import EinsteinEvolution
import JointAnalytic
import Reality

noncomputable section
namespace Treelabs.TimeEvolution
open Treelabs.TimeChart Treelabs.EvolutionProgram Treelabs.EinsteinEvolution Metric
open Treelabs.Cauchy (Reflects reflects_derivative)
set_option maxHeartbeats 2000000

def solution (Λ : ℝ) (ini : Slot → Field) (i : Slot) (p : ℂ × Point) :=
  total (fun n => series numbers (rhs Λ) ini n i) p.1 p.2

theorem joint_time_analytic (Λ : ℝ) (ini : Slot → Field)
    (hi : ∀ i, AnalyticAt ℂ (ini i) 0) (i : Slot) :
    AnalyticAt ℂ (solution Λ ini i) 0 := by
  obtain ⟨R,hR,K,hK,h1,hI,hF⟩ := analytic_inputs Λ ini hi
  obtain ⟨M,hM,L,hL,_,hV⟩ := formal_evolution_bound (rhs Λ) (first_order Λ) numbers ini
    R K 1 h1 hK zero_le_one hI hF
  let r := R/2
  let ρ := min r (r/(2*L))
  have hr : 0 < r := by dsimp [r]; positivity
  have hρ : 0 < ρ := lt_min hr (by positivity)
  have hrr : 2*r ≤ R := by dsimp [r]; linarith
  let V := series numbers (rhs Λ) ini
  let f (n : Nat) (p : ℂ × Point) := p.1^n*V n i p.2
  have han (n : Nat) : AnalyticOnNhd ℂ (f n) (ball 0 ρ) := by
    intro p hp
    have hh : ‖p‖ < ρ := by simpa using hp
    have hx : ‖p.2‖ < R := by have := (norm_snd_le p).trans_lt (hh.trans_le (min_le_left ..)); linarith
    exact (((ContinuousLinearMap.fst ℂ ℂ Point).analyticAt p).pow n).mul
      (((hV n i).1 _ (by simpa using hx)).comp ((ContinuousLinearMap.snd ℂ ℂ Point).analyticAt p))
  have hb (n : Nat) (p : ℂ × Point) (hp : ‖p‖ < ρ) :
      ‖f n p‖ ≤ M*(1/2:ℝ)^n := by
    have hx := (norm_snd_le p).trans (hp.le.trans (min_le_left ..))
    have hval : ‖V n i p.2‖ ≤ M*(L/r)^n := by
      simpa using interior_estimate hr hrr hL.le hM.le (by decide : 0 ≤ 1) (hV n i) _ hx
    have ht := (norm_fst_le p).trans_lt (hp.trans_le (min_le_right r (r/(2*L))))
    have ht' : ‖p.1‖*(L/r) ≤ 1/2 := by
      have := (lt_div_iff₀ (by positivity : 0 < 2*L)).mp ht
      field_simp; linarith
    calc
      _ ≤ ‖p.1‖^n*(M*(L/r)^n) := by simpa [f,norm_mul,norm_pow] using
                                      mul_le_mul_of_nonneg_left hval (by positivity : 0 ≤ ‖p.1‖^n)
      _ = M*(‖p.1‖*(L/r))^n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht' _) hM.le
  exact Treelabs.JointAnalytic.analytic_sum hρ f (fun n => M*(1/2)^n) (fun n => by positivity)
    ((summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖ < 1)).mul_left M) han hb

theorem axis_fixed (i : Axis) : star (axis i) = axis i := by
  ext j
  by_cases h : j=i
  · subst j; simp [axis]
  · simp [axis,Pi.single_eq_of_ne h]

private theorem eval_star (P : Expr) (U : Coefficients) (n : Nat)
    (hU : ∀ k ≤ n, ∀ i, Reflects (U k i)) : Reflects (eval numbers U P n) := by
  induction P generalizing n with
  | known c => intro z; simp [eval,numbers]; split_ifs <;> simp
  | var i => exact hU n le_rfl i
  | dx i p ih => exact reflects_derivative _ _ (axis_fixed i) (ih n hU)
  | neg p ih => intro z; simpa [eval] using congrArg Neg.neg (ih n hU z)
  | add p q ip iq => intro z; simp [eval,ip n hU z,iq n hU z]
  | mul p q ip iq =>
    intro z
    simp only [eval,star_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hl := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [ip k (fun j hj => hU j (hj.trans hl)) z,
      iq (n-k) (fun j hj => hU j (hj.trans (Nat.sub_le _ _))) z,star_mul']

theorem solution_real (Λ : ℝ) (ini : Slot → Field) (hi : ∀ i, Reflects (ini i))
    (i : Slot) : Reflects (solution Λ ini i) := by
  let V := series numbers (rhs Λ) ini
  have hc : ∀ n i, Reflects (V n i) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro j
      cases n with
      | zero => exact hi j
      | succ n =>
        intro z
        simp only [V,series_succ]
        rw [eval_star _ _ n (fun k hk => ih k (Nat.lt_succ_of_le hk)) z]
        simp [V,star_div₀]
  intro p
  change _ = (starRingEnd ℂ) (∑' n, p.1^n*V n i p.2)
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro n
  change (star p.1)^n*V n i (star p.2) = _
  rw [hc]; simp
end Treelabs.TimeEvolution
