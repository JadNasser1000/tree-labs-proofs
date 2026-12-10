import FreeOverlap
import Mathlib.Analysis.Analytic.IsolatedZeros
noncomputable section
namespace Treelabs.RealIdentity
open Treelabs.SeedCharts Treelabs.Nagumo Metric Filter
open scoped Topology
private theorem freq (P : ℂ → Prop) (h : ∀ t : ℝ, |t|<1 → P t) : ∃ᶠ z in 𝓝[≠] (0:ℂ), P z := by
  have cont : Tendsto (Complex.ofReal : ℝ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      Filter.mem_of_superset (self_mem_nhdsWithin : ({(0:ℝ)}ᶜ) ∈ 𝓝[≠] 0) fun x hx => Complex.ofReal_ne_zero.mpr hx⟩
  by_contra! e
  have small : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t|<1 :=
    (show ∀ᶠ t : ℝ in 𝓝 0, |t|<1 by filter_upwards [ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ)<1)] with t ht; simpa [Real.norm_eq_abs] using ht).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,hn⟩ := (small.and (cont e)).exists
  exact hn (h t ht)

abbrev C (ι : Type) := ι → ℂ
abbrev R (ι : Type) := ι → ℝ
def inc {ι : Type} (y : R ι) : C ι := fun i => y i
/-- Holomorphic equality on a real ball implies holomorphic equality on
a smaller complex ball. The estimate is uniform in auxiliary parameters. -/
theorem extend {ι : Type} [Fintype ι] (f g : C ι → ℂ) (r : ℝ) (_hr : 0<r)
    (hf : AnalyticOnNhd ℂ f (ball 0 r)) (hg : AnalyticOnNhd ℂ g (ball 0 r))
    (he : ∀ y : R ι, ‖inc y‖<r → f (inc y)=g (inc y)) (z : C ι) (hz : ‖z‖<r/3) :
    f z=g z := by
  let x : R ι := fun i => (z i).re
  let y : R ι := fun i => (z i).im
  let line := fun a : ℂ => inc x+a • inc y
  have hx : ‖inc x‖ ≤ ‖z‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i =>
    (show ‖(inc x) i‖ ≤ ‖z i‖ by simpa [inc,x,Real.norm_eq_abs] using Complex.abs_re_le_norm (z i)).trans (norm_le_pi_norm z i)
  have hy : ‖inc y‖ ≤ ‖z‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i =>
    (show ‖(inc y) i‖ ≤ ‖z i‖ by simpa [inc,y,Real.norm_eq_abs] using Complex.abs_im_le_norm (z i)).trans (norm_le_pi_norm z i)
  have inside (a : ℂ) (h : ‖a‖<2) : ‖line a‖<r := by
    have H := norm_add_le (inc x) (a • inc y)
    change ‖line a‖ ≤ _ at H
    rw [norm_smul] at H
    linarith [mul_le_mul h.le hy (norm_nonneg _) (by norm_num : (0:ℝ)≤2)]
  have analytic (a : ℂ) : AnalyticAt ℂ line a :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  let B := ball (0:ℂ) 2
  have applyA (u : C ι → ℂ) (hu : AnalyticOnNhd ℂ u (ball 0 r)) : AnalyticOnNhd ℂ (u ∘ line) B := by
    intro a ha; apply (hu _ ?_).comp (analytic a)
    simpa using inside a (by simpa [B] using ha)
  have e : ∃ᶠ a in 𝓝[≠] (0:ℂ), (f ∘ line) a=(g ∘ line) a := by
    apply freq; intro t ht
    let w := fun i => x i+t*y i
    have L : line (t:ℂ)=inc w := by funext i; simp [line,w,inc]
    have small := inside (t:ℂ) (by simpa [Real.norm_eq_abs] using ht.trans (by norm_num : (1:ℝ)<2))
    simp only [Function.comp_apply,L] at small ⊢; exact he _ small
  have result := (applyA f hf).eqOn_of_preconnected_of_frequently_eq (applyA g hg)
    (convex_ball (0:ℂ) 2).isPreconnected (mem_ball_self (by norm_num)) e
  have hI : Complex.I ∈ B := by simp [B]
  have hit : line Complex.I=z := by
    funext i
    change ((z i).re:ℂ)+Complex.I*((z i).im:ℂ)=z i
    rw [mul_comm]; exact Complex.re_add_im _
  simpa only [Function.comp_apply,hit] using result hI
end Treelabs.RealIdentity
