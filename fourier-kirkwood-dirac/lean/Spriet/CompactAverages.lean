module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology

namespace Spriet

/-- On a decreasing family of closed windows with compact first member, every continuous
orbit equal to its target on the intersection approaches that target uniformly. -/
theorem uniform_on_compact_windows {X E : Type*} [TopologicalSpace X] [PseudoMetricSpace E]
    (D : ℕ → Set X) (hc : IsCompact (D 0)) (hd : ∀ n, IsClosed (D n))
    (hn : Antitone D) (f : X → E) (hf : Continuous f) (a : E)
    (hfix : ∀ x ∈ ⋂ n, D n, f x = a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ D n, dist (f x) a < ε := by
  let bad := D 0 ∩ {x | ε ≤ dist (f x) a}
  have hb : IsCompact bad := hc.inter_right (isClosed_le continuous_const
    (hf.dist continuous_const))
  have hdis : Disjoint bad (⋂ n, D n) := by
    rw [Set.disjoint_left]
    intro x hx hi
    have h := hx.2
    simp [hfix x hi, not_le.mpr hε] at h
  obtain ⟨N, hN⟩ := hb.elim_directed_family_closed D hd hdis hn.directed_ge
  filter_upwards [eventually_ge_atTop N] with n hNn x hx
  by_contra! he
  exact Set.disjoint_left.mp hN ⟨hn (Nat.zero_le n) hx, he⟩ (hn hNn hx)

/-- Probability averages over the shrinking windows converge in the norm of the target
Banach space, with no stronger topology required of the orbit. -/
theorem tendsto_probability_window_integral {X E : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (D : ℕ → Set X) (hc : IsCompact (D 0)) (hd : ∀ n, IsClosed (D n))
    (hn : Antitone D) (f : X → E) (hf : Continuous f) (a : E)
    (hfix : ∀ x ∈ ⋂ n, D n, f x = a)
    (μ : ℕ → Measure X) [∀ n, IsProbabilityMeasure (μ n)]
    (hs : ∀ n, ∀ᵐ x ∂μ n, x ∈ D n) (hi : ∀ n, Integrable f (μ n)) :
    Tendsto (fun n => ∫ x, f x ∂μ n) atTop (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [uniform_on_compact_windows D hc hd hn f hf a hfix (half_pos hε)] with n h
  rw [dist_eq_norm]
  have hbound : ∀ᵐ x ∂μ n, ‖f x - a‖ ≤ ε / 2 := by
    filter_upwards [hs n] with x hx
    simpa only [dist_eq_norm] using (h x hx).le
  have havg := norm_integral_le_of_norm_le_const hbound
  rw [integral_sub (hi n) (integrable_const a)] at havg
  exact lt_of_le_of_lt (by simpa using havg : ‖(∫ x, f x ∂μ n) - a‖ ≤ ε / 2)
    (half_lt_self hε)

end Spriet
