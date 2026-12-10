import GreenIdentity

namespace ModularTwelve
open Real Filter Set
open scoped Topology

private theorem edge_sites_unbounded (U : ℝ) : ∃ N : ℕ,U<edgeSite N := by
  have cp : 0<edgeCountCoefficient := by unfold edgeCountCoefficient edgeDensityCoefficient; positivity
  let V := max U 1
  have vp : 0<V := one_pos.trans_le (le_max_right _ _)
  obtain ⟨N,hn⟩ := exists_nat_gt (V^(3/2:ℝ)*edgeCountCoefficient)
  have h : V^(3/2:ℝ)<((N:ℝ)+7/4)/edgeCountCoefficient := (lt_div_iff₀ cp).mpr (by linarith only [hn])
  have a := rpow_lt_rpow (rpow_nonneg vp.le (3/2:ℝ)) h (by norm_num : (0:ℝ)<2/3)
  rw [←rpow_mul vp.le,show (3/2:ℝ)*(2/3)=1 by norm_num,rpow_one] at a
  exact ⟨N,(le_max_left U 1).trans_lt a⟩

/-- Actual physical energy threshold on every fixed charge-rescaled edge interval. -/
theorem projected_positive_scaled_edge_window (U : ℝ) :
    ∀ᶠ d : ℝ in atTop,∀ x : ℝ,0≤x → x≤spinEdge+U/edgeScale d →
      seedThreshold d≤d*x^2/3 → 0<projectedSeed d (d*x^2/3) := by
  obtain ⟨N,hN⟩ := edge_sites_unbounded U
  have zoom := (fixed_edge_quantile N).eventually_const_lt hN
  filter_upwards [zoom,projected_positive_fixed_edge_cells N,eventually_gt_atTop (0:ℝ)] with d z H dp
  intro x xp xu en
  have sp : 0<edgeScale d := rpow_pos_of_pos dp _
  have hi : U/edgeScale d<spinSite d N-spinEdge := (div_lt_iff₀ sp).mpr (by
    change U<edgeScale d*(spinSite d N-spinEdge) at z; linarith only [z])
  have lo : spinSite d 0≤x := by
    apply le_of_sq_le_sq _ xp
    change d*(spinSite d 0)^2/3+1≤d*x^2/3 at en
    apply (le_of_mul_le_mul_left _ dp)
    linarith only [en]
  exact H x lo (by linarith only [hi,xu]) en

/-- Some nondecreasing charge-dependent edge width tends to infinity in edge units.
Strict positivity holds simultaneously throughout that window in physical energy. -/
theorem projected_positive_diverging_edge_window :
    ∃ R : ℝ → ℕ,Monotone R ∧ Tendsto R atTop atTop ∧
      ∀ᶠ d : ℝ in atTop,∀ x : ℝ,0≤x → x≤spinEdge+(R d:ℝ)/edgeScale d →
        seedThreshold d≤d*x^2/3 → 0<projectedSeed d (d*x^2/3) := by
  classical
  let P := fun (n : ℕ) (d : ℝ) => ∀ x : ℝ,0≤x → x≤spinEdge+(n:ℝ)/edgeScale d →
      seedThreshold d≤d*x^2/3 → 0<projectedSeed d (d*x^2/3)
  let Q := fun (d : ℝ) (n : ℕ) => ∀ r : ℝ,d≤r → P n r
  let R := fun d : ℝ => Nat.findGreatest (Q d) ⌊d⌋₊
  have good (n : ℕ) : ∀ᶠ d : ℝ in atTop,Q d n := by
    obtain ⟨a,ha⟩ := eventually_atTop.mp (projected_positive_scaled_edge_window (n:ℝ))
    filter_upwards [eventually_ge_atTop a] with d hd
    exact fun r dr => ha r (hd.trans dr)
  refine ⟨R,?_,?_,?_⟩
  · intro a b ab
    apply Nat.findGreatest_mono (fun n hn r hr => hn r (ab.trans hr)) (Nat.floor_mono ab)
  · apply tendsto_atTop.mpr
    intro n
    filter_upwards [good n,eventually_ge_atTop (n:ℝ)] with d q h
    exact Nat.le_findGreatest (Nat.le_floor h) q
  · filter_upwards [good 0] with d h
    exact (Nat.findGreatest_spec (Nat.zero_le ⌊d⌋₊) h) d le_rfl

end ModularTwelve
