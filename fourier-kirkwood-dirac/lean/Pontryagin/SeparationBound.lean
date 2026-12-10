module
/- Copyright (c) 2026 The pontryagin contributors. Apache License 2.0.
Modified for Lean 4.36.0. See PONTRYAGIN-NOTICE.md and LICENSE-PONTRYAGIN.txt. -/

public import Pontryagin.BochnerBound

@[expose] public section

noncomputable section
open Filter Function MeasureTheory Set Topology PontryaginDual
open scoped ComplexConjugate ComplexOrder ENNReal NNReal ZeroAtInfty CompactlySupported Pointwise
namespace MeasureTheory
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
include μ in

theorem exists_positiveType_cc_eq_one (U : Set G) (hU : U ∈ nhds (1 : G)) :
    ∃ f : G → ℂ, IsPositiveType f ∧ Continuous f ∧ HasCompactSupport f ∧
      tsupport f ⊆ U ∧ f 1 = 1 := by
  
  obtain ⟨V, hVopen, hV1, hVsub⟩ := exists_open_nhds_one_mul_subset hU
  set V' : Set G := V ∩ V⁻¹ with hV'def
  have hV'nhds : V' ∈ nhds (1 : G) :=
    Filter.inter_mem (hVopen.mem_nhds hV1)
      (inv_mem_nhds_one G (hVopen.mem_nhds hV1))
  obtain ⟨h, hhc, hhs, hh0, hhsupp, hhint⟩ := exists_normalized_bump μ V' hV'nhds
  set hC : G → ℂ := fun x => ((h x : ℝ) : ℂ) with hhCdef
  have hhCc : Continuous hC := Complex.continuous_ofReal.comp hhc
  have hhCs : HasCompactSupport hC := hhs.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hhCsupp : tsupport hC ⊆ V' := by
    refine subset_trans (closure_mono fun x hx => ?_) hhsupp
    simp only [mem_support] at hx ⊢
    exact fun h0 => hx (by rw [hhCdef]; simp [h0])
  set e : G → ℂ := mconv μ hC (mstar hC) with hedef
  have hec : Continuous e := hhCc.mconv μ hhCs hhCc.mstar hhCs.mstar
  have hes : HasCompactSupport e := hhCs.mconv μ hhCs.mstar
  have hpt : IsPositiveType e := isPositiveType_mconv_mstar μ hhCc hhCs
  
  have hesupp : tsupport e ⊆ U := by
    calc tsupport e ⊆ tsupport hC * tsupport (mstar hC) :=
          tsupport_mconv_subset μ hhCs hhCs.mstar
      _ = tsupport hC * (tsupport hC)⁻¹ := by rw [tsupport_mstar]
      _ ⊆ V' * V'⁻¹ := Set.mul_subset_mul hhCsupp (Set.inv_subset_inv.mpr hhCsupp)
      _ ⊆ V * V := by
          refine Set.mul_subset_mul (Set.inter_subset_left) ?_
          rw [hV'def, Set.inter_inv, inv_inv]
          exact Set.inter_subset_right
      _ ⊆ U := hVsub
  
  have he1 : e 1 = ((∫ y, ‖hC y‖ ^ 2 ∂μ : ℝ) : ℂ) := mconv_mstar_self_one μ hC
  have hr : 0 < ∫ y, ‖hC y‖ ^ 2 ∂μ := by
    have hsqeq : (fun y => ‖hC y‖ ^ 2) = fun y => h y ^ 2 := funext fun y => by
      show ‖((h y : ℝ) : ℂ)‖ ^ 2 = h y ^ 2
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hsqeq]
    obtain ⟨x₀, hx₀⟩ : ∃ x₀, h x₀ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      rw [show h = fun _ => (0 : ℝ) from funext hcon] at hhint
      simp at hhint
    have hsqc : Continuous fun y => h y ^ 2 := by fun_prop
    have hsqs : HasCompactSupport fun y => h y ^ 2 := by
      refine hhs.mono fun y hy => ?_
      simp only [mem_support] at hy ⊢
      exact fun h0 => hy (by rw [h0]; ring)
    exact integral_pos_of_integrable_nonneg_ne_zero (x := x₀) hsqc
      (hsqc.integrable_of_hasCompactSupport hsqs) (fun y => sq_nonneg _)
      (pow_ne_zero 2 hx₀)
  set r : ℝ := ∫ y, ‖hC y‖ ^ 2 ∂μ with hrdef
  refine ⟨r⁻¹ • e, hpt.smul_of_nonneg (inv_nonneg.mpr hr.le), hec.const_smul r⁻¹,
    hes.mono (support_const_smul_subset r⁻¹ e), ?_, ?_⟩
  · exact subset_trans (closure_mono (support_const_smul_subset r⁻¹ e)) hesupp
  · show r⁻¹ • e 1 = 1
    rw [he1, Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne',
      Complex.ofReal_one]

include μ

theorem common_kernel_fixes_positive {a : G} (ha : ∀ χ : PontryaginDual G, χ a = 1)
    {φ : G → ℂ} (hp : IsPositiveType φ) (hc : Continuous φ) (hs : HasCompactSupport φ) :
    φ a = φ 1 := by
  let d := fun t => φ (a*t) - φ t
  have hd : Continuous d := (hc.comp (continuous_const.mul continuous_id)).sub hc
  have hdS : HasCompactSupport d := by
    have hh := hs.mtranslate a⁻¹
    have eq : (mtranslate a⁻¹ φ - φ) = d := funext fun t => by simp [d,mtranslate_apply]
    exact eq ▸ hh.sub hs
  have hd0 := ae_eq_zero_of_forall_integral_mul_eq_zero (μ := μ) (hd.integrable_of_hasCompactSupport hdS) (by
    intro f hfc hfs
    have hft : ccFourierC0 μ (mtranslate a f) (hfc.mtranslate _) (hfs.mtranslate _) = ccFourierC0 μ f hfc hfs := by
      ext χ
      change fourierTransform μ (mtranslate a f) χ = fourierTransform μ f χ
      rw [fourierTransform_mtranslate,ha,Circle.coe_one,_root_.map_one,one_mul]
    have h := posPairing_toLpCc_congr μ hp hc (hfc.mtranslate _) (hfs.mtranslate _) hfc hfs hft
    rw [posPairing_toLpCc,posPairing_toLpCc] at h
    have hchange := integral_mul_left_eq_self (μ := μ) (fun t => mtranslate a f t * φ t) a
    simp only [mtranslate_apply,inv_mul_cancel_left] at hchange
    have h₁ : Integrable (fun t => φ (a*t)*f t) μ := ((hc.comp (continuous_const.mul continuous_id)).mul hfc).integrable_of_hasCompactSupport hfs.mul_left
    have h₂ : Integrable (fun t => φ t * f t) μ := (hc.mul hfc).integrable_of_hasCompactSupport hfs.mul_left
    simp only [d,sub_mul,integral_sub h₁ h₂,sub_eq_zero]
    simpa only [mul_comm] using hchange.trans h)
  have heq := hd.ae_eq_iff_eq (g := fun _ => (0 : ℂ)) continuous_const (μ := μ)
  have hh := congrFun (heq.mp hd0) 1
  simpa [d,sub_eq_zero] using hh

theorem spectral_characters_separate (x y : G) (hxy : x ≠ y) :
    ∃ χ : PontryaginDual G, χ x ≠ χ y := by
  by_contra h
  push Not at h
  let a := x / y
  have ha : a ≠ 1 := div_ne_one.mpr hxy
  have hk (χ : PontryaginDual G) : χ a = 1 := (map_div χ x y).trans (div_eq_one.mpr (h χ))
  obtain ⟨φ,hp,hc,hs,hU,h1⟩ := exists_positiveType_cc_eq_one μ ({a}ᶜ) ((isOpen_compl_singleton (x := a)).mem_nhds ha.symm)
  have hz : φ a = 0 := by
    by_contra hn
    exact hU (subset_tsupport _ (show a ∈ Function.support φ from hn)) rfl
  have h' := common_kernel_fixes_positive μ hk hp hc hs
  simp [hz,h1] at h'

end MeasureTheory
