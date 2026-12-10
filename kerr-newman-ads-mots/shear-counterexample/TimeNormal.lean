import TimeSum
import Mathlib.Analysis.Calculus.Deriv.Pow

noncomputable section
namespace Treelabs.TimeEvolution
open TimeChart Metric Filter
open scoped Topology
theorem normal_sum {R r L A : ℝ} {F : Nat → Field}
    (hr : 0 < r) (hR : 2*r ≤ R) (hL : 0 < L) (hA : 0 ≤ A)
    (hf : ∀ n, Control R L A n 0 (F n)) (t : ℂ) (ht : ‖t‖ < r/(2*L))
    (z : Point) (hz : ‖z‖ ≤ r) :
    HasDerivAt (fun w => total F w z) (∑' n : Nat, t^n * (((n:ℂ)+1)*F (n+1) z)) t := by
  let V := ball (0:ℂ) (r/(2*L))
  have hv : t ∈ V := by simpa [V] using ht
  have halfBound (w : ℂ) (hw : w ∈ V) : ‖w‖*(L/r) ≤ 1/2 := by
    have hn : ‖w‖ < r/(2*L) := by simpa [V] using hw
    have he := (lt_div_iff₀ (by positivity : 0 < 2*L)).mp hn
    field_simp; linarith
  have hgeom : Summable (fun n : Nat => ((n:ℝ)+1)*(1/2:ℝ)^n) := by
    have ha := summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1/2:ℝ)) (by norm_num)
    have hb := summable_geometric_of_norm_lt_one (x := (1/2:ℝ)) (by norm_num)
    simpa only [pow_one,add_mul,one_mul] using ha.add hb
  have htail : HasDerivAt (fun w : ℂ => ∑' n : Nat, w^(n+1)*F (n+1) z)
      (∑' n : Nat, t^n * (((n:ℂ)+1)*F (n+1) z)) t := by
    apply hasDerivAt_tsum_of_isPreconnected (g := fun n (w:ℂ) => w^(n+1)*F (n+1) z)
      (g' := fun n w => w^n*(((n:ℂ)+1)*F (n+1) z))
      (hgeom.mul_left (A*(L/r))) isOpen_ball (convex_ball (0:ℂ) _).isPreconnected
      (t := V) (y₀ := 0)
    · intro n w _
      apply (((hasDerivAt_id w).fun_pow (n+1)).mul_const (F (n+1) z)).congr_deriv
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,id_eq,mul_one]; ring
    · intro n w hw
      have h := interior_estimate hr hR hL.le hA (by decide : 0 ≤ 1) (hf (n+1)) z hz
      simp only [pow_zero,div_one,pow_succ] at h
      rw [norm_mul,norm_mul,norm_pow,← Nat.cast_succ,Complex.norm_natCast,Nat.cast_succ]
      have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ ‖w‖*(L/r)) (halfBound w hw) n
      calc
        _ ≤ ‖w‖^n*(((n:ℝ)+1)*(A*((L/r)^n*(L/r)))) := by gcongr
        _ = (A*(L/r)*((n:ℝ)+1))*(‖w‖*(L/r))^n := by rw [mul_pow]; ring
        _ ≤ _ := by rw [mul_assoc]; gcongr
    · exact mem_ball_self (by positivity)
    · simp
    · exact hv
  apply (htail.const_add (F 0 z)).congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hv] with w hw
  have hs := (series_norm_summable hr hR hL.le hA (by decide) hf w
    (by linarith [halfBound w hw]) z hz).of_norm
  simpa [total] using hs.tsum_eq_zero_add

end Treelabs.TimeEvolution
