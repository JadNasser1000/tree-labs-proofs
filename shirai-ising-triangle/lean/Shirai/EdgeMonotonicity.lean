module

public import Shirai.RowDerivative
public import Shirai.FiniteLaw
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import all Shirai.EdgeDerivative
import all Shirai.HeatBath
import Mathlib.Tactic.Linarith

public section
namespace Shirai

open Set Filter Topology

/-- Residual inequalities for a single observed site. The two lag tests are shared by
all three sites. The time-two sign is needed only at an endpoint of the varied 01 edge. -/
structure Edge01Signs (b c a : ℝ) (i : Site) : Prop where
  atOne : 0 ≤ deriv (fun t => cycleA (along b c t)) a + deriv (fun t => cycleB (along b c t)) a
  atFloor : 0 ≤ rowFloor (along b c a) * deriv (fun t => cycleA (along b c t)) a +
    deriv (fun t => cycleB (along b c t)) a
  atEndpoint : i ≠ .two → 0 ≤ deriv (power01 b c 2 i) a

/-- Explicit certificate interface. Both directions use the quotient and product rule witnesses. -/
theorem edge01Signs_iff_rational {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (i : Site) :
    Edge01Signs b c a i ↔
      0 ≤ (cycleAJet b c a).slope + (cycleBJet b c a).slope ∧
      0 ≤ rowFrac (min (a * b) (min (a * c) (b * c))) * (cycleAJet b c a).slope + (cycleBJet b c a).slope ∧
      (i ≠ .two → 0 ≤ (powerJet b c a 2 i).slope) := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have hc' : 0 < c := by linarith
  rw [← (cycleA_hasDerivAt ha' hb' hc').deriv, ← (cycleB_hasDerivAt ha' hb' hc').deriv,
      ← rowFloor_eq_min_product ha hb hc, ← (power01_hasDerivAt ha' hb' hc' 2 i).deriv]
  exact ⟨fun h => ⟨h.atOne, h.atFloor, h.atEndpoint⟩, fun ⟨p, q, r⟩ => ⟨p, q, r⟩⟩

theorem power01_deriv_nonneg_of_signs {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (i : Site) (hs : Edge01Signs b c a i) (n : ℕ) :
    0 ≤ deriv (power01 b c n i) a := by
  have hj : (along b c a).ferro := ⟨ha, hb, hc⟩
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have hc' : 0 < c := by linarith
  have hA := (cycleA_hasDerivAt ha' hb' hc').differentiableAt.hasDerivAt
  have hB := (cycleB_hasDerivAt ha' hb' hc').differentiableAt.hasDerivAt
  have hpow (k : ℕ) := (power01_hasDerivAt ha' hb' hc' k i).differentiableAt.hasDerivAt
  have base2 : 0 ≤ deriv (power01 b c 2 i) a := by
    by_cases hi : i = .two
    · subst i; exact opposite_second_nonneg ha hb hc
    · exact hs.atEndpoint hi
  have h := recurrence_deriv_nonneg (fun k => power01 b c k i)
    (fun t => cycleA (along b c t)) (fun t => cycleB (along b c t)) a (rowFloor (along b c a))
    _ _ _ _ hA hB (cycle_coefficients_nonneg hj).1 (cycle_coefficients_nonneg hj).2
    (fun k => Eventually.of_forall fun t => q_power_recurrence (along b c t) k (fun _ => 1) i)
    (fun k => (q_power_window hj k i).1) (fun k => (q_power_window hj k i).2.1)
    (fun k => (q_power_window hj k i).2.2) hs.atOne hs.atFloor (power01_zero_hasDerivAt b c a i)
    (hpow 1) (power01_one_deriv_nonneg ha' hb' hc' i) (hpow 2) base2 n
  exact h.2

/-- Signs are imposed only on the open interior. The endpoints require continuity alone. -/
theorem power01_monotoneOn_of_signs {b c l r : ℝ} (hl : 1 ≤ l) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (i : Site) (hs : ∀ a ∈ Ioo l r, Edge01Signs b c a i) (n : ℕ) :
    MonotoneOn (power01 b c n i) (Icc l r) := by
  have hp {x : ℝ} (hx : x ∈ Icc l r) :=
    power01_hasDerivAt (lt_of_lt_of_le (show 0 < l by linarith) hx.1)
      (show 0 < b by linarith) (show 0 < c by linarith) n i
  apply monotoneOn_of_deriv_nonneg (convex_Icc l r)
  · exact fun x hx => (hp hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hp (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact power01_deriv_nonneg_of_signs (hl.trans hx.1.le) hb hc i (hs x hx) n

/-- Physical conclusion under the remaining signs. The forward-law expectation from all plus,
at every discrete update time, is monotone over the entire closed interval of edge 01. -/
theorem allPlus_mean_monotoneOn_edge01_of_signs {b c l r : ℝ} (hl : 1 ≤ l) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (i : Site) (hs : ∀ a ∈ Ioo l r, Edge01Signs b c a i) (t : ℕ) :
    MonotoneOn (fun a => ∑ τ : State, law (along b c a) allPlus t τ * spin i τ) (Icc l r) := by
  intro x hx y hy hxy
  have hjx : (along b c x).ferro := ⟨hl.trans hx.1, hb, hc⟩
  have hjy : (along b c y).ferro := ⟨hl.trans hy.1, hb, hc⟩
  have h := physicalMean_le_of_powers hjx hjy i
    (fun n => power01_monotoneOn_of_signs hl hb hc i hs n hx hy hxy) t
  simpa only [law_expectation] using
    (show (step (along b c x))^[t] (spin i) allPlus ≤ (step (along b c y))^[t] (spin i) allPlus from h)

end Shirai
