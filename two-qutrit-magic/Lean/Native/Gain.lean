import R3.Four
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Exact entropy comparison in natural logarithms. The numerical interval
uses only comparisons of integer powers, without floating-point arithmetic. -/
noncomputable section
namespace R3.Magic

def magic2 (f : State) : ℝ := -Real.log (purity f)

theorem magic2_at_sharp {f : State} (h : purity f = 17/81) :
    magic2 f = Real.log (81/17) := by
  rw [magic2, h, ← Real.log_inv]
  norm_num

theorem magic2_at_product_optimum {f : State} (h : purity f = 1/4) :
    magic2 f = Real.log 4 := by
  rw [magic2, h, ← Real.log_inv]
  norm_num

theorem magic2_le_of_purity_ge {f : State} {p : ℝ} (hp : 0 < p)
    (h : p ≤ purity f) : magic2 f ≤ Real.log p⁻¹ := by
  rw [magic2, Real.log_inv]
  exact neg_le_neg (Real.log_le_log hp h)

theorem positive_purity3 (f : State) (hf : energy f = 1) : 0 < purity f :=
  lt_of_lt_of_le (by norm_num) (sic_bound f hf)

/-- The entropy wording is equivalent to the original global purity claim. -/
theorem qutrit_entropy_iff : QutritClaim ↔
    IsGreatest {m | ∃ f : State, energy f = 1 ∧ magic2 f = m} (Real.log (81/17)) := by
  constructor
  · intro h
    obtain ⟨f,hf,he⟩ := attain3
    refine ⟨⟨f,hf,magic2_at_sharp he⟩, ?_⟩
    rintro m ⟨g,hg,rfl⟩
    have t := magic2_le_of_purity_ge (by norm_num) (h g hg)
    norm_num at t
    exact t
  · intro h f hf
    have t := h.2 (show magic2 f ∈ {m | ∃ g : State, energy g = 1 ∧ magic2 g = m}
      from ⟨f,hf,rfl⟩)
    have w : Real.log (81/17) = -Real.log (17/81) := by
      rw [← Real.log_inv]
      norm_num
    rw [magic2, w, neg_le_neg_iff] at t
    exact (Real.log_le_log_iff (by norm_num) (positive_purity3 f hf)).mp t

set_option exponentiation.threshold 30000 in
theorem gain_percent :
    let gain := 100 * (Real.log (81 / 17) / Real.log 4 - 1)
    1261 / 100 < gain ∧ gain < 1262 / 100 := by
  have h : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have p : 0 < (81 / 17 : ℝ) := by norm_num
  have lo : (4:ℝ)^11261 < (81/17:ℝ)^10000 := by
    rw [div_pow, lt_div_iff₀ (by positivity)]
    exact_mod_cast (show (4:ℕ)^11261 * 17^10000 < 81^10000 by decide +kernel)
  have hi : (81/17:ℝ)^10000 < (4:ℝ)^11262 := by
    rw [div_pow, div_lt_iff₀ (by positivity)]
    exact_mod_cast (show (81:ℕ)^10000 < 4^11262 * 17^10000 by decide +kernel)
  have a := Real.log_lt_log (by positivity) lo
  have b := Real.log_lt_log (by positivity) hi
  rw [Real.log_pow, Real.log_pow] at a b
  push_cast at a b
  dsimp
  constructor <;> field_simp <;> linarith

theorem magic_gain_witness :
    ∃ f : State, energy f = 1 ∧
    1261/100 < 100 * (magic2 f / Real.log 4 - 1) ∧
    100 * (magic2 f / Real.log 4 - 1) < 1262/100 := by
  obtain ⟨f,hf,he⟩ := attain3
  refine ⟨f,hf,?_⟩
  rw [magic2_at_sharp he]
  exact gain_percent

end R3.Magic
#print axioms R3.Magic.qutrit_entropy_iff
#print axioms R3.Magic.gain_percent
#print axioms R3.Magic.magic_gain_witness
