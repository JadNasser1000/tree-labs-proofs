import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

namespace ModularTwelve
open Real Set Filter Chebyshev Nat
open scoped Topology

/-- The prime-number-theorem specialization needed for every fixed epsilon and every
admissible logarithmic cutoff, including cutoffs which vary nonmonotonically with c. -/
theorem logarithmic_period_window {ε : ℝ} (he : 0<ε) : ∀ᶠ c : ℝ in atTop,
    ∀ Q : ℕ,(Q:ℝ)≤(1-ε)*log c → (lcmUpto Q:ℝ)≤2*((c-1)/24) := by
  let b := 1-min ε (1/2:ℝ)
  have mpos : 0<min ε (1/2:ℝ) := lt_min he (by norm_num)
  have bp : 0<b := by dsimp [b]; linarith only [min_le_right ε (1/2:ℝ)]
  have b1 : b<1 := by dsimp [b]; linarith only [mpos]
  let γ := (1+b)/2
  have gb : b<γ := by dsimp [γ]; linarith
  have g1 : γ<1 := by dsimp [γ]; linarith
  have X : Tendsto (fun c : ℝ => b*log c) atTop atTop := tendsto_log_atTop.const_mul_atTop bp
  have p := (tendsto_psi_div_atTop.comp X).eventually_lt_const (show 1<γ/b from (lt_div_iff₀ bp).2 (by linarith only [gb]))
  have dec := (tendsto_rpow_neg_atTop (sub_pos.mpr g1)).eventually_lt_const (show (0:ℝ)<1/24 by norm_num)
  filter_upwards [p,dec,eventually_ge_atTop (2:ℝ)] with c h d hc
  intro Q hq
  have cp : 0<c := by linarith
  have lc : 0<log c := log_pos (by linarith)
  have qle : (Q:ℝ)≤b*log c := hq.trans (mul_le_mul_of_nonneg_right (by dsimp [b]; linarith only [min_le_left ε (1/2:ℝ)]) lc.le)
  have cm := psi_mono qle
  rw [psi_eq_log_lcmUpto] at cm
  change psi (b*log c)/(b*log c)<γ/b at h
  have H := (div_lt_iff₀ (mul_pos bp lc)).mp h
  rw [show γ/b*(b*log c)=γ*log c by field_simp] at H
  have lcp : 0<(lcmUpto Q:ℝ) := by exact_mod_cast lcmUpto_pos Q
  have L := exp_le_exp.mpr (cm.trans H.le)
  rw [exp_log lcp,mul_comm γ,←Real.rpow_def_of_pos cp] at L
  have eq : c^γ=c*c^(-(1-γ)) := by
    calc
      c^γ=c^(1+(-(1-γ))) := by congr 1; ring
      _=c^(1:ℝ)*c^(-(1-γ)) := Real.rpow_add cp _ _
      _=_ := by rw [Real.rpow_one]
  have M := mul_le_mul_of_nonneg_left d.le cp.le
  rw [←eq] at M
  linarith only [L,M,hc]
end ModularTwelve

