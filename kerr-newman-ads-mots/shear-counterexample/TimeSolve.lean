import TimeRecurrence
import TimeNormal

noncomputable section
namespace Treelabs.TimeEvolution
open Metric TimeChart EvolutionProgram Filter
open scoped Topology
set_option maxHeartbeats 1800000

/-- Evaluate an expression on actual fields, including their coordinate
Fréchet derivatives. Only the known analytic input is summed from coefficients. -/
def value (ext : Ext) (u : Slot → Field) (t : ℂ) : Expr → Field
  | .known a => total (ext a) t
  | .var i => u i
  | .neg a => -value ext u t a
  | .add a b => value ext u t a + value ext u t b
  | .mul a b => value ext u t a * value ext u t b
  | .dx i a => D i (value ext u t a)

theorem angular_component_sum {R r L A : ℝ} {F : Nat → Field}
    (hr : 0 < r) (hR : 2*r ≤ R) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hf : ∀ n, Control R L A n 0 (F n)) (t : ℂ) (ht : ‖t‖*(L/r) < 1)
    (z : Point) (hz : ‖z‖ < r) (i : Fin 3) :
    D i (total F t) z = total (fun n => D i (F n)) t z := by
  have hh := (angular_sum hr hR hL hA hf t ht z hz).fderiv
  have hs : Summable fun n : Nat => t^n • fderiv ℂ (F n) z := by
    apply Summable.of_norm_bounded ((summable_geometric_of_norm_lt_one
      (x := ‖t‖*(L/r)) (by rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]; exact ht)).mul_left
      (2*Real.exp 1*A/r))
    intro n
    rw [norm_smul,norm_pow,mul_pow]
    have he := interior_derivative hr hR hL hA (hf n) z hz.le
    calc
      _ ≤ ‖t‖^n*((2*Real.exp 1*A/r)*(L/r)^n) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by ring
  unfold D
  rw [hh]
  exact (ContinuousLinearMap.apply ℂ ℂ (axis i)).map_tsum hs

theorem sum_expression (ext : Ext) (U : Coefficients) (P : Expr) (R r L M : ℝ)
    (hr : 0 < r) (hrR : 2*r ≤ R) (hR : R ≤ 1) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (ho : order P ≤ 1) (hp : Inputs ext R L M P)
    (hU : ∀ n i, Control R L M n 0 (U n i)) (t : ℂ) (ht : ‖t‖*(L/r) < 1) :
    Set.EqOn (value ext (fun i => total (fun n => U n i) t) t P)
      (total (eval ext U P) t) (ball 0 r) := by
  have bound (Q : Expr) (hq : order Q ≤ 1) (hi : Inputs ext R L M Q) (n : Nat) :=
    expression_majorant ext U R L M hR hL hM Q n hq hi (fun k _ => hU k)
  have hs (Q : Expr) (hq : order Q ≤ 1) (hi : Inputs ext R L M Q) (y : Point) (hy : y ∈ ball 0 r) :=
    series_norm_summable hr hrR hL (cost_nonneg M hM Q) hq (bound Q hq hi) t ht y
      (by simpa using (Metric.mem_ball.mp hy).le)
  induction P with
  | known a => exact fun _ _ => rfl
  | var i => exact fun _ _ => rfl
  | neg a ia =>
    intro z hz
    change -_ = _
    rw [ia ho hp hz]
    simp [total,eval,tsum_neg]
  | add a b ia ib =>
    intro z hz
    have ha := (Nat.le_max_left _ _).trans ho
    have hb := (Nat.le_max_right _ _).trans ho
    simp only [value,Pi.add_apply]
    rw [ia ha hp.1 hz,ib hb hp.2 hz]
    simp only [total,eval,Pi.add_apply,mul_add]
    exact ((hs a ha hp.1 z hz).of_norm.tsum_add (hs b hb hp.2 z hz).of_norm).symm
  | mul a b ia ib =>
    intro z hz
    have ha := (Nat.le_add_right _ _).trans ho
    have hb := (Nat.le_add_left _ _).trans ho
    simp only [value,Pi.mul_apply]
    rw [ia ha hp.1 hz,ib hb hp.2 hz]
    unfold total
    rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (hs a ha hp.1 z hz) (hs b hb hp.2 z hz)]
    apply tsum_congr
    intro n
    simp only [eval,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have eqn := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    calc
      _ = t^(k+(n-k))*(eval ext U a k z*eval ext U b (n-k) z) := by rw [pow_add]; ring
      _ = _ := by rw [eqn]
  | dx i a ia =>
    intro z hz
    have hzero : order a = 0 := by change order a + 1 ≤ 1 at ho; omega
    have hao : order a ≤ 1 := by omega
    have he := ia hao hp
    have ev : value ext (fun i => total (fun n => U n i) t) t a =ᶠ[𝓝 z] total (eval ext U a) t := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      exact he hy
    change (fderiv ℂ _ z) _ = _
    rw [ev.fderiv_eq]
    exact angular_component_sum hr hrR hL (cost_nonneg M hM a)
      (by simpa only [hzero] using bound a hao hp) t ht z (by simpa using hz) i

/-- Local Cauchy solution of a first-order evolution system in three spatial variables
on a product of complex balls. The hypotheses bound only the supplied chart
data. Every normal and angular derivative in the conclusion is an ordinary
analytic derivative of a summed function. -/
theorem local_time_solution (P : Slot → Expr) (order_one : ∀ i, order (P i) ≤ 1) (ext : Ext) (ini : Slot → Field)
    (R K B : ℝ) (hr : 0 < R) (hR : R ≤ 1) (hk : 0 ≤ K) (hb : 0 ≤ B)
    (hi : ∀ i, Hol R (ini i) ∧ Bound R 0 K (ini i))
    (hd : ∀ i, Raw ext R K B (P i)) :
    ∃ ε > 0, ∃ u : ℂ → Slot → Field,
      (u = fun t i => total (fun n => series ext P ini n i) t) ∧
      (∀ i z, ‖z‖ < R/2 → u 0 i z = ini i z) ∧
      ∀ t, ‖t‖ < ε → ∀ i z, ‖z‖ < R/2 →
        HasDerivAt (fun w => u w i z) (value ext (u t) t (P i) z) t := by
  obtain ⟨M,hm,L,hl,hinput,hU⟩ := formal_evolution_bound P order_one ext ini R K B hR hk hb hi hd
  let r := R/2
  let U := series ext P ini
  let u := fun t i => total (fun n => U n i) t
  have hr' : 0 < r := by dsimp [r]; positivity
  have hrR : 2*r ≤ R := by dsimp [r]; linarith
  refine ⟨r/(2*L),by positivity,u,rfl,?_,?_⟩
  · intro i z _
    simp [u,total,zero_pow_eq,series,formal,U]
  · intro t ht i z hz
    have hn := normal_sum hr' hrR hl hm.le (fun n => hU n i) t ht z hz.le
    have ht' : ‖t‖*(L/r) < 1 := by
      have hh := (lt_div_iff₀ (by positivity : 0 < 2*L)).mp ht
      field_simp; nlinarith [mul_nonneg (norm_nonneg t) hl.le]
    have he := sum_expression ext U (P i) R r L M hr' hrR hR hl.le hm.le
      (order_one i) (hinput i) hU t ht'
    apply hn.congr_deriv
    rw [he (by simpa using hz : z ∈ ball (0:Point) r)]
    unfold total
    apply tsum_congr
    intro n
    rw [series_succ]
    have hne : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (by positivity : (n:ℝ)+1 ≠ 0)
    dsimp only [U]
    field_simp

end Treelabs.TimeEvolution
