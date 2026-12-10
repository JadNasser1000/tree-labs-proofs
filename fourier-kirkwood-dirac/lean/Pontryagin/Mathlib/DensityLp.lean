module
/- Copyright (c) 2026 The pontryagin contributors. Apache License 2.0.
Modified for Lean 4.36.0. See PONTRYAGIN-NOTICE.md and LICENSE-PONTRYAGIN.txt. -/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Function Topology
open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.Regular]

theorem exists_continuous_eLpNorm_indicator_sub_le' (p : ℝ≥0∞) (hp : p ≠ ∞) (c : ℂ)
    {s : Set X} (hs : MeasurableSet s) (hsμ : μ s < ∞) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ g : X → ℂ, eLpNorm (g - s.indicator fun _ => c) p μ ≤ δ ∧
      Continuous g ∧ HasCompactSupport g := by
  obtain ⟨δ₂, δ₂pos, hδ₂⟩ := exists_Lp_half ℂ μ p hδ
  obtain ⟨η, ηpos, hη⟩ := exists_eLpNorm_indicator_le hp c δ₂pos.ne'
  have hη' : (η : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 ηpos.ne'
  
  obtain ⟨k, hks, hk_comp, hμsk⟩ := hs.exists_isCompact_sdiff_lt hsμ.ne hη'
  have hk_meas : MeasurableSet k := hk_comp.isClosed.measurableSet
  
  obtain ⟨U, hkU, hU_open, -, hμUk⟩ :=
    hk_meas.exists_isOpen_sdiff_lt ((measure_mono hks).trans_lt hsμ).ne hη'
  
  obtain ⟨f, hf1, hf0, hf_supp, hf_icc⟩ :=
    exists_continuous_one_zero_of_isCompact hk_comp hU_open.isClosed_compl
      (disjoint_compl_right_iff_subset.mpr hkU)
  have hg_cont : Continuous fun x => f x • c := (map_continuous f).smul continuous_const
  have hg_supp : HasCompactSupport fun x => f x • c := by
    refine hf_supp.mono fun x hx => ?_
    simp only [Function.mem_support] at hx ⊢
    intro hfx
    exact hx (by rw [hfx, zero_smul])
  refine ⟨fun x => f x • c, ?_, hg_cont, hg_supp⟩
  
  have hA_meas : AEStronglyMeasurable ((fun x => f x • c) - k.indicator fun _ => c) μ :=
    hg_cont.aestronglyMeasurable.sub (aestronglyMeasurable_const.indicator hk_meas)
  have hB_meas : AEStronglyMeasurable
      ((k.indicator fun _ => c) - s.indicator fun _ => c) μ :=
    (aestronglyMeasurable_const.indicator hk_meas).sub
      (aestronglyMeasurable_const.indicator hs)
  have hA : eLpNorm ((fun x => f x • c) - k.indicator fun _ => c) p μ
      ≤ eLpNorm ((U \ k).indicator fun _ => c) p μ := by
    refine eLpNorm_mono hA_meas fun x => ?_
    simp only [Pi.sub_apply]
    by_cases hxk : x ∈ k
    · simp [Set.indicator_of_mem hxk, hf1 hxk, norm_nonneg]
    · by_cases hxU : x ∈ U
      · simp only [Set.indicator_of_notMem hxk, sub_zero,
          Set.indicator_of_mem (show x ∈ U \ k from ⟨hxU, hxk⟩), norm_smul]
        refine mul_le_of_le_one_left (norm_nonneg c) ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_icc x).1]
        exact (hf_icc x).2
      · have hfx : f x = 0 := hf0 hxU
        simp [Set.indicator_of_notMem hxk,
          Set.indicator_of_notMem (fun h : x ∈ U \ k => hxU h.1), hfx]
  have hB : eLpNorm ((k.indicator fun _ => c) - s.indicator fun _ => c) p μ
      ≤ eLpNorm ((s \ k).indicator fun _ => c) p μ := by
    refine eLpNorm_mono hB_meas fun x => ?_
    simp only [Pi.sub_apply]
    by_cases hxk : x ∈ k
    · simp [Set.indicator_of_mem hxk, Set.indicator_of_mem (hks hxk), norm_nonneg]
    · by_cases hxs : x ∈ s
      · simp only [Set.indicator_of_notMem hxk, Set.indicator_of_mem hxs,
          Set.indicator_of_mem (show x ∈ s \ k from ⟨hxs, hxk⟩), zero_sub, norm_neg]
        exact le_rfl
      · simp [Set.indicator_of_notMem hxk, Set.indicator_of_notMem hxs,
          Set.indicator_of_notMem (fun h : x ∈ s \ k => hxs h.1)]
  have hcomb := hδ₂ _ _ (hA.trans (hη _ hμUk.le (hU_open.measurableSet.diff hk_meas).nullMeasurableSet)) (hB.trans (hη _ hμsk.le (hs.diff hk_meas).nullMeasurableSet))
  rw [sub_add_sub_cancel] at hcomb
  exact hcomb.le

theorem MemLp.exists_hasCompactSupport_eLpNorm_sub_le' {p : ℝ≥0∞}
    (hp : p ≠ ∞) {f : X → ℂ} (hf : MemLp f p μ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : X → ℂ, Continuous g ∧ HasCompactSupport g ∧ MemLp g p μ ∧
      eLpNorm (f - g) p μ ≤ ε := by
  have h0P : ∀ (c : ℂ) (s : Set X), MeasurableSet s → μ s < ∞ → ∀ (δ : ℝ≥0∞), δ ≠ 0 →
      ∃ g : X → ℂ, eLpNorm (g - s.indicator fun _ => c) p μ ≤ δ ∧
        Continuous g ∧ HasCompactSupport g :=
    fun c s hs hsμ δ hδ => exists_continuous_eLpNorm_indicator_sub_le' p hp c hs hsμ hδ
  have h1P : ∀ f g : X → ℂ, Continuous f ∧ HasCompactSupport f →
      Continuous g ∧ HasCompactSupport g →
      Continuous (f + g) ∧ HasCompactSupport (f + g) :=
    fun f g hf hg => ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  obtain ⟨g, hg_norm, hg_cont, hg_supp⟩ :=
    hf.induction_dense hp (fun g => Continuous g ∧ HasCompactSupport g) (fun c {_} h hμ {_} hδ => h0P c _ h hμ _ hδ) h1P hε
  exact ⟨g, hg_cont, hg_supp, hg_cont.memLp_of_hasCompactSupport hg_supp, hg_norm⟩

theorem dense_ccLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Dense {F : Lp ℂ p μ |
      ∃ f : X → ℂ, Continuous f ∧ HasCompactSupport f ∧ ⇑F =ᵐ[μ] f} := by
  rw [Metric.dense_iff]
  intro F r hr
  have hr2 : ENNReal.ofReal (r / 2) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (half_pos hr)).ne'
  obtain ⟨g, hgc, hgs, hgLp, hg⟩ :=
    (Lp.memLp F).exists_hasCompactSupport_eLpNorm_sub_le' hp hr2
  refine ⟨hgLp.toLp g, Metric.mem_ball.mpr ?_, g, hgc, hgs, hgLp.coeFn_toLp⟩
  have hae : ⇑(hgLp.toLp g - F) =ᵐ[μ] g - ⇑F := by
    filter_upwards [Lp.coeFn_sub (hgLp.toLp g) F, hgLp.coeFn_toLp] with x hx1 hx2
    rw [hx1, Pi.sub_apply, hx2, Pi.sub_apply]
  calc dist (hgLp.toLp g) F
      = (eLpNorm (⇑(hgLp.toLp g - F)) p μ).toReal := by
        rw [dist_eq_norm, Lp.norm_def]
    _ = (eLpNorm (⇑F - g) p μ).toReal := by
        rw [eLpNorm_congr_ae hae, eLpNorm_sub_comm]
    _ ≤ (ENNReal.ofReal (r / 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hg
    _ = r / 2 := ENNReal.toReal_ofReal (half_pos hr).le
    _ < r := half_lt_self hr

theorem dense_ccL2 :
    Dense {F : Lp ℂ 2 μ |
      ∃ f : X → ℂ, Continuous f ∧ HasCompactSupport f ∧ ⇑F =ᵐ[μ] f} :=
  dense_ccLp 2 ENNReal.ofNat_ne_top

end MeasureTheory
