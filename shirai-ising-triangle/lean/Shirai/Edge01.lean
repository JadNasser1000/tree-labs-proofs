module

public import Shirai.LagSigns
public import Shirai.EndpointSigns

public section
namespace Shirai
open Set

theorem edge01_signs {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (i : Site) :
    Edge01Signs b c a i := by
  refine ⟨lag_one_nonneg ha hb hc, lag_floor_nonneg ha hb hc, ?_⟩
  obtain ⟨h₀, h₁⟩ := endpoints_second_nonneg ha hb hc
  cases i with
  | zero => exact fun _ => h₀
  | one => exact fun _ => h₁
  | two => exact fun h => (h rfl).elim

/-- Finite-time forward-law mean at any observed site, starting at all plus. -/
noncomputable def meanPlus (j : Bonds) (t : ℕ) (i : Site) :=
  ∑ τ : State, law j allPlus t τ * spin i τ

theorem allPlus_mean_monotone_edge01 {b c : ℝ} (hb : 1 ≤ b) (hc : 1 ≤ c) (t : ℕ) (i : Site) :
    MonotoneOn (fun a => meanPlus (along b c a) t i) (Ici 1) := by
  intro x hx y hy hxy
  have h := allPlus_mean_monotoneOn_edge01_of_signs (l := x) (r := y) hx hb hc i
    (fun a ha => edge01_signs (hx.trans ha.1.le) hb hc i) t
  exact h ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy

end Shirai
