module
/- Copyright (c) 2026 The pontryagin contributors. Apache License 2.0.
Modified for Lean 4.36.0. See PONTRYAGIN-NOTICE.md and LICENSE-PONTRYAGIN.txt. -/

public import Pontryagin.PositiveType
public import Pontryagin.UnitizationSpectrum
public import Pontryagin.FourierDense
public import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology PontryaginDual
open scoped Pointwise ComplexConjugate ComplexOrder ENNReal NNReal ZeroAtInfty CompactlySupported

namespace MeasureTheory

section C0Density

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]

theorem _root_.ZeroAtInftyContinuousMap.exists_hasCompactSupport_norm_sub_le (u : C₀(X, ℂ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : C₀(X, ℂ), HasCompactSupport ⇑w ∧ ‖w - u‖ ≤ ε := by
  
  have hsmall : {x : X | ‖u x‖ < ε} ∈ Filter.cocompact X := by
    have h1 : Tendsto ⇑u (Filter.cocompact X) (nhds 0) := u.zero_at_infty'
    have h2 := h1 (Metric.ball_mem_nhds (0 : ℂ) hε)
    refine Filter.mem_of_superset h2 fun x hx => ?_
    simpa [Metric.mem_ball, dist_zero_right] using hx
  obtain ⟨K₀, hK₀comp, hK₀sub⟩ := Filter.mem_cocompact.mp hsmall
  
  obtain ⟨ψ, hψ1, -, hψs, hψ01⟩ :=
    exists_continuous_one_zero_of_isCompact hK₀comp isClosed_empty (Set.disjoint_empty K₀)
  have hwc : Continuous fun x => ((ψ x : ℝ) : ℂ) * u x :=
    (Complex.continuous_ofReal.comp ψ.continuous).mul (map_continuous u)
  have hws : HasCompactSupport fun x => ((ψ x : ℝ) : ℂ) * u x := by
    refine hψs.mono fun x hx => ?_
    simp only [mem_support] at hx ⊢
    intro h0
    exact hx (by rw [h0, Complex.ofReal_zero, zero_mul])
  refine ⟨⟨⟨fun x => ((ψ x : ℝ) : ℂ) * u x, hwc⟩, hws.is_zero_at_infty⟩, hws, ?_⟩
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine (BoundedContinuousFunction.norm_le hε.le).mpr fun x => ?_
  show ‖((ψ x : ℝ) : ℂ) * u x - u x‖ ≤ ε
  by_cases hx : x ∈ K₀
  · have h1 : ψ x = 1 := hψ1 hx
    rw [h1, Complex.ofReal_one, one_mul, sub_self, norm_zero]
    exact hε.le
  · have hxs : ‖u x‖ < ε := hK₀sub hx
    have hb : ‖((ψ x : ℝ) : ℂ) * u x - u x‖ = ‖((ψ x - 1 : ℝ) : ℂ)‖ * ‖u x‖ := by
      rw [← norm_mul]
      congr 1
      push_cast
      ring
    have h01 := hψ01 x
    have hle1 : ‖((ψ x - 1 : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [h01.1, h01.2], by linarith [h01.1, h01.2]⟩
    calc ‖((ψ x : ℝ) : ℂ) * u x - u x‖
        = ‖((ψ x - 1 : ℝ) : ℂ)‖ * ‖u x‖ := hb
      _ ≤ 1 * ε := mul_le_mul hle1 hxs.le (norm_nonneg _) zero_le_one
      _ = ε := one_mul ε

end C0Density

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

section Equicontinuity

theorem _root_.IsCompact.exists_nhds_one_forall_norm_char_sub_one_le
    {Q : Set (PontryaginDual G)} (hQ : IsCompact Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ W ∈ nhds (1 : G), ∀ χ ∈ Q, ∀ x ∈ W, ‖(χ x : ℂ) - 1‖ ≤ ε := by
  obtain ⟨C, hCcomp, hCnhds⟩ := exists_compact_mem_nhds (1 : G)
  have hrpos : 0 < min (ε / 2) Real.pi := lt_min (by linarith) Real.pi_pos
  set N : Set (PontryaginDual G) :=
    {ψ | ∀ x ∈ C, ‖(ψ x : ℂ) - 1‖ < min (ε / 2) Real.pi} with hNdef
  have hN : N ∈ nhds (1 : PontryaginDual G) :=
    PontryaginDual.eventually_uniform_arc hCcomp hrpos (min_le_right _ _)
  have hUχ : ∀ χ₀ : PontryaginDual G,
      (fun χ : PontryaginDual G => χ / χ₀) ⁻¹' N ∈ nhds χ₀ := by
    intro χ₀
    have hc : Continuous fun χ : PontryaginDual G => χ / χ₀ :=
      continuous_id.div' continuous_const
    have h1 : N ∈ nhds ((fun χ : PontryaginDual G => χ / χ₀) χ₀) := by
      simpa [div_self'] using hN
    exact hc.continuousAt.preimage_mem_nhds h1
  obtain ⟨t, -, hcover⟩ :=
    hQ.elim_nhds_subcover (fun χ₀ => (fun χ : PontryaginDual G => χ / χ₀) ⁻¹' N)
      fun χ₀ _ => hUχ χ₀
  have hVmem : ∀ χ₀ : PontryaginDual G,
      {x : G | ‖(χ₀ x : ℂ) - 1‖ < ε / 2} ∈ nhds (1 : G) := by
    intro χ₀
    have hc : Continuous fun x : G => ‖(χ₀ x : ℂ) - 1‖ :=
      ((continuous_induced_dom.comp (map_continuous χ₀)).sub continuous_const).norm
    have h1 : Set.Iio (ε / 2) ∈ nhds ((fun x : G => ‖(χ₀ x : ℂ) - 1‖) 1) := by
      have h2 : ((χ₀ (1 : G) : Circle) : ℂ) = 1 := by rw [_root_.map_one, Circle.coe_one]
      simpa [h2] using Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2)
    exact hc.continuousAt.preimage_mem_nhds h1
  refine ⟨C ∩ ⋂ χ₀ ∈ t, {x : G | ‖(χ₀ x : ℂ) - 1‖ < ε / 2},
    Filter.inter_mem hCnhds ((Filter.biInter_finset_mem t).mpr fun χ₀ _ => hVmem χ₀),
    fun χ hχQ x hx => ?_⟩
  obtain ⟨hxC, hxV⟩ := hx
  obtain ⟨χ₀, hχ₀t, hχdiv⟩ : ∃ χ₀ ∈ t, χ / χ₀ ∈ N := by
    have h := hcover hχQ
    simpa only [Set.mem_iUnion, Set.mem_preimage, exists_prop] using h
  have h1 : ‖(χ x : ℂ) - (χ₀ x : ℂ)‖ ≤ ε / 2 := by
    rw [PontryaginDual.norm_coe_sub_coe]
    exact ((hχdiv x hxC).trans_le (min_le_left _ _)).le
  have h2 : ‖(χ₀ x : ℂ) - 1‖ ≤ ε / 2 := (Set.mem_iInter₂.mp hxV χ₀ hχ₀t).le
  calc ‖(χ x : ℂ) - 1‖
      = ‖((χ x : ℂ) - (χ₀ x : ℂ)) + ((χ₀ x : ℂ) - 1)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖(χ x : ℂ) - (χ₀ x : ℂ)‖ + ‖(χ₀ x : ℂ) - 1‖ := norm_add_le _ _
    _ ≤ ε := by linarith

end Equicontinuity

section PosPairing

variable {φ : G → ℂ} (hφ : IsPositiveType φ) (hφc : Continuous φ)

include hφ hφc

theorem integrable_coeFn_mul_posType (F : Lp ℂ 1 μ) :
    Integrable (fun x => F x * φ x) μ :=
  (L1.integrable_coeFn F).mul_bdd hφc.aestronglyMeasurable
    (Eventually.of_forall fun x => hφ.norm_apply_le x)

def posPairing : Lp ℂ 1 μ →L[ℂ] ℂ :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun F : Lp ℂ 1 μ => ∫ x, F x * φ x ∂μ
      map_add' := fun F K => by
        rw [← integral_add (integrable_coeFn_mul_posType μ hφ hφc F)
          (integrable_coeFn_mul_posType μ hφ hφc K)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add F K] with x hx
        rw [hx, Pi.add_apply, add_mul]
      map_smul' := fun c F => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c F] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc] }
    ⟨(φ 1).re, fun F => by
      calc ‖∫ x, F x * φ x ∂μ‖
          ≤ ∫ x, ‖F x‖ * (φ 1).re ∂μ := by
            refine norm_integral_le_of_norm_le (((L1.integrable_coeFn F).norm).mul_const _)
              (Eventually.of_forall fun x => ?_)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hφ.norm_apply_le x) (norm_nonneg _)
        _ = (φ 1).re * ‖F‖ := by
            rw [integral_mul_const, ← L1.norm_eq_integral_norm, mul_comm]⟩

@[simp]
theorem posPairing_apply (F : Lp ℂ 1 μ) :
    posPairing μ hφ hφc F = ∫ x, F x * φ x ∂μ := rfl

theorem norm_posPairing_apply_le (F : Lp ℂ 1 μ) :
    ‖posPairing μ hφ hφc F‖ ≤ (φ 1).re * ‖F‖ := by
  rw [posPairing_apply]
  calc ‖∫ x, F x * φ x ∂μ‖
      ≤ ∫ x, ‖F x‖ * (φ 1).re ∂μ := by
        refine norm_integral_le_of_norm_le (((L1.integrable_coeFn F).norm).mul_const _)
          (Eventually.of_forall fun x => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hφ.norm_apply_le x) (norm_nonneg _)
    _ = (φ 1).re * ‖F‖ := by
        rw [integral_mul_const, ← L1.norm_eq_integral_norm, mul_comm]

theorem posPairing_toLpCc (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f) :
    posPairing μ hφ hφc (toLpCc μ f hfc hfs) = ∫ x, f x * φ x ∂μ := by
  rw [posPairing_apply]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toLpCc μ f hfc hfs] with x hx
  rw [hx]

theorem posPairing_L1star (F : Lp ℂ 1 μ) :
    posPairing μ hφ hφc (L1star μ F) = conj (posPairing μ hφ hφc F) := by
  have h1 : posPairing μ hφ hφc (L1star μ F) = ∫ x, conj (F x⁻¹) * φ x ∂μ := by
    rw [posPairing_apply]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_L1star μ F] with x hx
    rw [hx, mstar_apply]
  rw [h1]
  calc ∫ x, conj (F x⁻¹) * φ x ∂μ
      = ∫ x, conj (F x⁻¹) * φ x⁻¹⁻¹ ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        show conj (F x⁻¹) * φ x = conj (F x⁻¹) * φ x⁻¹⁻¹
        rw [inv_inv]
    _ = ∫ x, conj (F x) * φ x⁻¹ ∂μ :=
        integral_inv_eq_self (fun x => conj (F x) * φ x⁻¹) μ
    _ = ∫ x, conj (F x * φ x) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        show conj (F x) * φ x⁻¹ = conj (F x * φ x)
        rw [hφ.apply_inv x, ← _root_.map_mul]
    _ = conj (∫ x, F x * φ x ∂μ) := integral_conj
    _ = conj (posPairing μ hφ hφc F) := by rw [posPairing_apply]

theorem posPairing_star_mul_self_nonneg (F : Lp ℂ 1 μ) :
    0 ≤ posPairing μ hφ hφc (mulCLM μ (L1star μ F) F) := by
  have hcont : Continuous fun K : Lp ℂ 1 μ =>
      posPairing μ hφ hφc (mulCLM μ (L1star μ K) K) := by
    apply (posPairing μ hφ hφc).continuous.comp
    exact (mulCLM μ).continuous₂.comp ((continuous_L1star μ).prodMk continuous_id)
  have hclosed : IsClosed ((fun K : Lp ℂ 1 μ =>
      posPairing μ hφ hφc (mulCLM μ (L1star μ K) K)) ⁻¹' {z : ℂ | 0 ≤ z}) :=
    (isClosed_Ici (a := (0 : ℂ))).preimage hcont
  have hsub : (ccSubmodule μ : Set (Lp ℂ 1 μ)) ⊆ (fun K : Lp ℂ 1 μ =>
      posPairing μ hφ hφc (mulCLM μ (L1star μ K) K)) ⁻¹' {z : ℂ | 0 ≤ z} := by
    intro K hK
    obtain ⟨f, hfc, hfs, hf⟩ := (mem_ccSubmodule_iff μ).mp hK
    have hrw : K = toLpCc μ f hfc hfs := Lp.ext (hf.trans (coeFn_toLpCc μ f hfc hfs).symm)
    show 0 ≤ posPairing μ hφ hφc (mulCLM μ (L1star μ K) K)
    rw [hrw, L1star_toLpCc μ f hfc hfs,
      mulCLM_toLpCc μ (mstar f) f hfc.mstar hfs.mstar hfc hfs,
      posPairing_toLpCc μ hφ hφc _ _ _]
    exact hφ.integral_mconv_mstar_mul_nonneg μ hφc hfc hfs
  have huniv : (Set.univ : Set (Lp ℂ 1 μ)) ⊆ (fun K : Lp ℂ 1 μ =>
      posPairing μ hφ hφc (mulCLM μ (L1star μ K) K)) ⁻¹' {z : ℂ | 0 ≤ z} := by
    rw [← (dense_ccSubmodule μ).closure_eq]
    exact hclosed.closure_subset_iff.mpr hsub
  exact huniv (Set.mem_univ F)

end PosPairing

section CauchySchwarz

variable {φ : G → ℂ} (hφ : IsPositiveType φ) (hφc : Continuous φ)

include hφ hφc

theorem norm_posPairing_mul_sq_le (F K : Lp ℂ 1 μ) :
    ‖posPairing μ hφ hφc (mulCLM μ (L1star μ F) K)‖ ^ 2
      ≤ (posPairing μ hφ hφc (mulCLM μ (L1star μ F) F)).re
        * (posPairing μ hφ hφc (mulCLM μ (L1star μ K) K)).re := by
  set B : Lp ℂ 1 μ → Lp ℂ 1 μ → ℂ :=
    fun X Y => posPairing μ hφ hφc (mulCLM μ (L1star μ X) Y) with hBdef
  show ‖B F K‖ ^ 2 ≤ (B F F).re * (B K K).re
  have hBpos : ∀ X, 0 ≤ B X X := fun X => posPairing_star_mul_self_nonneg μ hφ hφc X
  have hBconj : ∀ X Y, conj (B X Y) = B Y X := by
    intro X Y
    calc conj (B X Y) = posPairing μ hφ hφc (L1star μ (mulCLM μ (L1star μ X) Y)) :=
          (posPairing_L1star μ hφ hφc _).symm
      _ = B Y X := by
          show posPairing μ hφ hφc (L1star μ (mulCLM μ (L1star μ X) Y))
            = posPairing μ hφ hφc (mulCLM μ (L1star μ Y) X)
          rw [L1star_mulCLM μ, L1star_L1star μ, mulCLM_comm μ]
  have hBsmul_left : ∀ (c : ℂ) (X Y : Lp ℂ 1 μ), B (c • X) Y = conj c * B X Y := by
    intro c X Y
    show posPairing μ hφ hφc (mulCLM μ (L1star μ (c • X)) Y)
      = conj c * posPairing μ hφ hφc (mulCLM μ (L1star μ X) Y)
    rw [L1star_smul μ, map_smul, smul_apply, map_smul, smul_eq_mul]
  have hBsmul_right : ∀ (c : ℂ) (X Y : Lp ℂ 1 μ), B X (c • Y) = c * B X Y := by
    intro c X Y
    show posPairing μ hφ hφc (mulCLM μ (L1star μ X) (c • Y))
      = c * posPairing μ hφ hφc (mulCLM μ (L1star μ X) Y)
    rw [map_smul, map_smul, smul_eq_mul]
  have hBadd_left : ∀ X X' Y : Lp ℂ 1 μ, B (X + X') Y = B X Y + B X' Y := by
    intro X X' Y
    show posPairing μ hφ hφc (mulCLM μ (L1star μ (X + X')) Y) = _
    rw [L1star_add μ, map_add, add_apply, map_add]
  have hBadd_right : ∀ X Y Y' : Lp ℂ 1 μ, B X (Y + Y') = B X Y + B X Y' := by
    intro X Y Y'
    show posPairing μ hφ hφc (mulCLM μ (L1star μ X) (Y + Y')) = _
    rw [map_add, map_add]
  have hFF : 0 ≤ (B F F).re := (Complex.nonneg_iff.mp (hBpos F)).1
  have hKK : 0 ≤ (B K K).re := (Complex.nonneg_iff.mp (hBpos K)).1
  rcases eq_or_ne (B F K) 0 with hz | hz
  · rw [hz, norm_zero]
    simpa using mul_nonneg hFF hKK
  · have hznorm : 0 < ‖B F K‖ := norm_pos_iff.mpr hz
    set z : ℂ := B F K with hzdef
    set u : ℂ := conj z / ((‖z‖ : ℝ) : ℂ) with hudef
    have hu_norm : ‖u‖ = 1 := by
      rw [hudef, norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg z), div_self hznorm.ne']
    have huz : u * z = ((‖z‖ : ℝ) : ℂ) := by
      rw [hudef, div_mul_eq_mul_div]
      rw [show conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]]
      rw [show ((‖z‖ ^ 2 : ℝ) : ℂ) = ((‖z‖ : ℝ) : ℂ) * ((‖z‖ : ℝ) : ℂ) by
        push_cast; ring]
      rw [mul_div_assoc, div_self (by exact_mod_cast hznorm.ne'), mul_one]
    have huu : conj u * u = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]
      norm_num
    set W : Lp ℂ 1 μ := u • K with hWdef
    have hBFW : B F W = ((‖z‖ : ℝ) : ℂ) := by
      rw [hWdef, hBsmul_right, ← hzdef]
      exact huz
    have hBWF : B W F = ((‖z‖ : ℝ) : ℂ) := by
      rw [← hBconj F W, hBFW, Complex.conj_ofReal]
    have hBWW : B W W = B K K := by
      rw [hWdef, hBsmul_left, hBsmul_right, ← mul_assoc, huu, one_mul]
    
    have hquad : ∀ t : ℝ,
        0 ≤ (B K K).re * (t * t) + 2 * ‖z‖ * t + (B F F).re := by
      intro t
      have h0 := hBpos ((t : ℂ) • W + F)
      have hexp : B ((t : ℂ) • W + F) ((t : ℂ) • W + F)
          = (t : ℂ) * ((t : ℂ) * B K K)
            + ((t : ℂ) * ((‖z‖ : ℝ) : ℂ) + ((t : ℂ) * ((‖z‖ : ℝ) : ℂ) + B F F)) := by
        have e1 : B ((t : ℂ) • W + F) ((t : ℂ) • W + F)
            = B ((t : ℂ) • W) ((t : ℂ) • W + F) + B F ((t : ℂ) • W + F) :=
          hBadd_left _ _ _
        have e2 : B ((t : ℂ) • W) ((t : ℂ) • W + F)
            = B ((t : ℂ) • W) ((t : ℂ) • W) + B ((t : ℂ) • W) F := hBadd_right _ _ _
        have e3 : B F ((t : ℂ) • W + F) = B F ((t : ℂ) • W) + B F F := hBadd_right _ _ _
        have e4 : B ((t : ℂ) • W) ((t : ℂ) • W) = conj (t : ℂ) * ((t : ℂ) * B W W) := by
          rw [hBsmul_left, hBsmul_right]
        have e5 : B ((t : ℂ) • W) F = conj (t : ℂ) * B W F := hBsmul_left _ _ _
        have e6 : B F ((t : ℂ) • W) = (t : ℂ) * B F W := hBsmul_right _ _ _
        rw [e1, e2, e3, e4, e5, e6, Complex.conj_ofReal, hBWW, hBWF, hBFW]
        ring
      rw [hexp] at h0
      have hre := (Complex.nonneg_iff.mp h0).1
      have hcompute : ((t : ℂ) * ((t : ℂ) * B K K)
          + ((t : ℂ) * ((‖z‖ : ℝ) : ℂ) + ((t : ℂ) * ((‖z‖ : ℝ) : ℂ) + B F F))).re
          = (B K K).re * (t * t) + 2 * ‖z‖ * t + (B F F).re := by
        simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
        ring
      rw [hcompute] at hre
      exact hre
    have hd := discrim_le_zero hquad
    rw [discrim] at hd
    show ‖z‖ ^ 2 ≤ (B F F).re * (B K K).re
    nlinarith [hd]

end CauchySchwarz

section FirstBound

variable {φ : G → ℂ} (hφ : IsPositiveType φ) (hφc : Continuous φ)

include hφ hφc

theorem norm_posPairing_sq_le (F : Lp ℂ 1 μ) :
    ‖posPairing μ hφ hφc F‖ ^ 2
      ≤ (φ 1).re * (posPairing μ hφ hφc (mulCLM μ (L1star μ F) F)).re := by
  have hCφ0 : 0 ≤ (φ 1).re := (Complex.nonneg_iff.mp hφ.apply_one_nonneg).1
  have hFF0 : 0 ≤ (posPairing μ hφ hφc (mulCLM μ (L1star μ F) F)).re :=
    (Complex.nonneg_iff.mp (posPairing_star_mul_self_nonneg μ hφ hφc F)).1
  set R : ℝ :=
    Real.sqrt ((φ 1).re * (posPairing μ hφ hφc (mulCLM μ (L1star μ F) F)).re) with hRdef
  
  have key : ∀ ε : ℝ, 0 < ε → ‖posPairing μ hφ hφc F‖ ≤ (φ 1).re * ε + R := by
    intro ε hε
    obtain ⟨U, hU, hUprop⟩ := L1G.exists_bump_mul_close μ (L1G.ofLp μ F) hε
    have hU' : U ∩ U⁻¹ ∈ nhds (1 : G) := Filter.inter_mem hU (inv_mem_nhds_one G hU)
    obtain ⟨h, hhc, hhs, hh0, hhsupp, hhint⟩ := exists_normalized_bump μ (U ∩ U⁻¹) hU'
    
    have hh'c : Continuous fun x : G => h x⁻¹ := hhc.comp continuous_inv
    have hsupp' : tsupport (fun x : G => h x⁻¹) = (tsupport h)⁻¹ := by
      have hs : support (fun x : G => h x⁻¹) = (support h)⁻¹ := by
        ext x
        simp only [mem_support, Set.mem_inv]
      unfold tsupport
      rw [hs, ← inv_closure]
    have hh's : HasCompactSupport fun x : G => h x⁻¹ := by
      have hcomp := IsCompact.inv (hhs : IsCompact (tsupport h))
      rwa [← hsupp'] at hcomp
    have hh'0 : ∀ x : G, 0 ≤ h x⁻¹ := fun x => hh0 x⁻¹
    have hh'supp : tsupport (fun x : G => h x⁻¹) ⊆ U := by
      rw [hsupp']
      intro x hx
      have h1 : x⁻¹ ∈ U ∩ U⁻¹ := hhsupp (Set.mem_inv.mp hx)
      have h2 : x⁻¹ ∈ U⁻¹ := h1.2
      rwa [Set.mem_inv, inv_inv] at h2
    have hh'int : ∫ x, h x⁻¹ ∂μ = 1 := (integral_inv_eq_self h μ).trans hhint
    
    set H : Lp ℂ 1 μ := toLpCc μ (fun x => ((h x : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp hhc) (hhs.comp_left Complex.ofReal_zero) with hHdef
    have hHnorm : ‖H‖ = 1 := L1G.norm_bump μ h hhc hhs hh0 hhint
    have hstarH : L1star μ H = toLpCc μ (fun x => ((h x⁻¹ : ℝ) : ℂ))
        (Complex.continuous_ofReal.comp hh'c) (hh's.comp_left Complex.ofReal_zero) := by
      rw [hHdef, L1star_toLpCc]
      refine toLpCc_congr μ _ _ _ _ ?_
      funext x
      show conj ((h x⁻¹ : ℝ) : ℂ) = ((h x⁻¹ : ℝ) : ℂ)
      exact Complex.conj_ofReal _
    
    have hclose : ‖mulCLM μ (L1star μ H) F - F‖ ≤ ε := by
      have hb := hUprop (fun x => h x⁻¹) hh'c hh's hh'0 hh'supp hh'int
      have heq : L1G.toLp μ (L1G.bump μ (fun x => h x⁻¹) hh'c hh's) = L1star μ H :=
        Eq.trans rfl hstarH.symm
      have he2 : L1G.toLp μ (L1G.bump μ (fun x => h x⁻¹) hh'c hh's * L1G.ofLp μ F)
          = mulCLM μ (L1star μ H) F := by
        rw [L1G.toLp_mul, heq, L1G.toLp_ofLp]
      calc ‖mulCLM μ (L1star μ H) F - F‖
          = ‖L1G.bump μ (fun x => h x⁻¹) hh'c hh's * L1G.ofLp μ F - L1G.ofLp μ F‖ := by
            rw [← he2]
            rfl
        _ ≤ ε := hb
    
    have hsplit : posPairing μ hφ hφc F
        = posPairing μ hφ hφc (F - mulCLM μ (L1star μ H) F)
          + posPairing μ hφ hφc (mulCLM μ (L1star μ H) F) := by
      rw [← map_add]
      congr 1
      abel
    have h1 : ‖posPairing μ hφ hφc (F - mulCLM μ (L1star μ H) F)‖ ≤ (φ 1).re * ε := by
      refine (norm_posPairing_apply_le μ hφ hφc _).trans ?_
      have h2 : ‖F - mulCLM μ (L1star μ H) F‖ ≤ ε := by
        rw [norm_sub_rev]
        exact hclose
      exact mul_le_mul_of_nonneg_left h2 hCφ0
    have h2 : ‖posPairing μ hφ hφc (mulCLM μ (L1star μ H) F)‖ ≤ R := by
      have hcs := norm_posPairing_mul_sq_le μ hφ hφc H F
      have hHH : (posPairing μ hφ hφc (mulCLM μ (L1star μ H) H)).re ≤ (φ 1).re := by
        calc (posPairing μ hφ hφc (mulCLM μ (L1star μ H) H)).re
            ≤ ‖posPairing μ hφ hφc (mulCLM μ (L1star μ H) H)‖ :=
              (le_abs_self _).trans (Complex.abs_re_le_norm _)
          _ ≤ (φ 1).re * ‖mulCLM μ (L1star μ H) H‖ := norm_posPairing_apply_le μ hφ hφc _
          _ ≤ (φ 1).re * (‖L1star μ H‖ * ‖H‖) :=
              mul_le_mul_of_nonneg_left (norm_mulCLM_apply_le μ _ _) hCφ0
          _ = (φ 1).re := by rw [norm_L1star μ, hHnorm, one_mul, mul_one]
      have hsq : ‖posPairing μ hφ hφc (mulCLM μ (L1star μ H) F)‖ ^ 2
          ≤ (φ 1).re * (posPairing μ hφ hφc (mulCLM μ (L1star μ F) F)).re :=
        hcs.trans (mul_le_mul_of_nonneg_right hHH hFF0)
      rw [hRdef]
      exact (Real.le_sqrt (norm_nonneg _) (mul_nonneg hCφ0 hFF0)).mpr hsq
    calc ‖posPairing μ hφ hφc F‖
        = ‖posPairing μ hφ hφc (F - mulCLM μ (L1star μ H) F)
            + posPairing μ hφ hφc (mulCLM μ (L1star μ H) F)‖ := by rw [← hsplit]
      _ ≤ ‖posPairing μ hφ hφc (F - mulCLM μ (L1star μ H) F)‖
            + ‖posPairing μ hφ hφc (mulCLM μ (L1star μ H) F)‖ := norm_add_le _ _
      _ ≤ (φ 1).re * ε + R := add_le_add h1 h2
  
  have hle : ‖posPairing μ hφ hφc F‖ ≤ R := by
    refine le_of_forall_pos_le_add fun ε' hε' => ?_
    have hεp : 0 < ε' / ((φ 1).re + 1) := by positivity
    refine (key _ hεp).trans ?_
    have h3 : (φ 1).re / ((φ 1).re + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have h2 : (φ 1).re * (ε' / ((φ 1).re + 1)) ≤ ε' := by
      calc (φ 1).re * (ε' / ((φ 1).re + 1))
          = ((φ 1).re / ((φ 1).re + 1)) * ε' := by ring
        _ ≤ 1 * ε' := mul_le_mul_of_nonneg_right h3 hε'.le
        _ = ε' := one_mul ε'
    linarith
  
  calc ‖posPairing μ hφ hφc F‖ ^ 2
      ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = (φ 1).re * (posPairing μ hφ hφc (mulCLM μ (L1star μ F) F)).re :=
        Real.sq_sqrt (mul_nonneg hCφ0 hFF0)

end FirstBound

section NpowHelpers

theorem L1G.npow_mul_npow (Q : L1G μ) (a b : ℕ) :
    L1G.npow μ Q a * L1G.npow μ Q b = L1G.npow μ Q (a + b + 1) := by
  induction a with
  | zero =>
    rw [L1G.npow_zero, Nat.zero_add, ← L1G.npow_succ]
  | succ a ih =>
    calc L1G.npow μ Q (a + 1) * L1G.npow μ Q b
        = Q * L1G.npow μ Q a * L1G.npow μ Q b := by rw [L1G.npow_succ]
      _ = Q * (L1G.npow μ Q a * L1G.npow μ Q b) := mul_assoc _ _ _
      _ = Q * L1G.npow μ Q (a + b + 1) := by rw [ih]
      _ = L1G.npow μ Q (a + b + 1 + 1) := (L1G.npow_succ μ Q (a + b + 1)).symm
      _ = L1G.npow μ Q (a + 1 + b + 1) := by
          congr 1
          omega

theorem L1G.star_npow (Q : L1G μ) (n : ℕ) :
    star (L1G.npow μ Q n) = L1G.npow μ (star Q) n := by
  induction n with
  | zero => rw [L1G.npow_zero, L1G.npow_zero]
  | succ n ih =>
    rw [L1G.npow_succ, star_mul, ih, mul_comm, L1G.npow_succ]

end NpowHelpers

section FourierBound

variable {φ : G → ℂ} (hφ : IsPositiveType φ) (hφc : Continuous φ)

include hφ hφc

theorem norm_posPairing_le_fourier (F : Lp ℂ 1 μ) :
    ‖posPairing μ hφ hφc F‖ ≤ (φ 1).re * ‖L1G.fourierC0 μ (L1G.ofLp μ F)‖ := by
  have hCφ0 : 0 ≤ (φ 1).re := (Complex.nonneg_iff.mp hφ.apply_one_nonneg).1
  set F' : L1G μ := L1G.ofLp μ F with hF'def
  set P' : L1G μ := star F' * F' with hP'def
  set C0 : ℝ := ‖L1G.fourierC0 μ F'‖ with hC0def
  have hC00 : 0 ≤ C0 := norm_nonneg _
  
  set a : ℕ → ℝ :=
    fun k => ‖posPairing μ hφ hφc (L1G.toLp μ (L1G.npow μ P' (2 ^ k - 1)))‖ with hadef
  have ha0 : ∀ k, 0 ≤ a k := fun k => norm_nonneg _
  
  have hPstar : star P' = P' := by
    rw [hP'def, star_mul, star_star]
  have hXstar : ∀ m : ℕ, star (L1G.npow μ P' m) = L1G.npow μ P' m := fun m => by
    rw [L1G.star_npow, hPstar]
  
  have hstep : ∀ k, a k ^ 2 ≤ (φ 1).re * a (k + 1) := by
    intro k
    have h5 := norm_posPairing_sq_le μ hφ hφc (L1G.toLp μ (L1G.npow μ P' (2 ^ k - 1)))
    have hL1s : L1star μ (L1G.toLp μ (L1G.npow μ P' (2 ^ k - 1)))
        = L1G.toLp μ (L1G.npow μ P' (2 ^ k - 1)) := by
      have hst := congrArg (L1G.toLp μ) (hXstar (2 ^ k - 1))
      rwa [L1G.star_def, L1G.toLp_ofLp] at hst
    have hidx : (2 ^ k - 1) + (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1 := by
      have hp : 1 ≤ 2 ^ k := Nat.two_pow_pos k
      have hq : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      omega
    have hmul : mulCLM μ (L1star μ (L1G.toLp μ (L1G.npow μ P' (2 ^ k - 1))))
        (L1G.toLp μ (L1G.npow μ P' (2 ^ k - 1)))
        = L1G.toLp μ (L1G.npow μ P' (2 ^ (k + 1) - 1)) := by
      rw [hL1s, ← L1G.toLp_mul, L1G.npow_mul_npow, hidx]
    rw [hmul] at h5
    refine h5.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hCφ0
    exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  
  have hiter : ∀ k, a 0 ^ (2 ^ k) ≤ (φ 1).re ^ (2 ^ k - 1) * a k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : a 0 ^ (2 ^ (k + 1)) = (a 0 ^ (2 ^ k)) ^ 2 := by
        rw [← pow_mul, pow_succ]
      have h2 : (a 0 ^ (2 ^ k)) ^ 2 ≤ ((φ 1).re ^ (2 ^ k - 1) * a k) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg (ha0 0) _) ih 2
      have h3 : ((φ 1).re ^ (2 ^ k - 1) * a k) ^ 2
          = (φ 1).re ^ ((2 ^ k - 1) * 2) * a k ^ 2 := by
        rw [mul_pow, ← pow_mul]
      have h4 : (φ 1).re ^ ((2 ^ k - 1) * 2) * a k ^ 2
          ≤ (φ 1).re ^ ((2 ^ k - 1) * 2) * ((φ 1).re * a (k + 1)) :=
        mul_le_mul_of_nonneg_left (hstep k) (pow_nonneg hCφ0 _)
      have h5 : (φ 1).re ^ ((2 ^ k - 1) * 2) * ((φ 1).re * a (k + 1))
          = (φ 1).re ^ ((2 ^ k - 1) * 2 + 1) * a (k + 1) := by
        rw [pow_succ]
        ring
      have h6 : (2 ^ k - 1) * 2 + 1 = 2 ^ (k + 1) - 1 := by
        have hp : 1 ≤ 2 ^ k := Nat.two_pow_pos k
        have hq : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
        omega
      calc a 0 ^ (2 ^ (k + 1)) = (a 0 ^ (2 ^ k)) ^ 2 := h1
        _ ≤ ((φ 1).re ^ (2 ^ k - 1) * a k) ^ 2 := h2
        _ = (φ 1).re ^ ((2 ^ k - 1) * 2) * a k ^ 2 := h3
        _ ≤ (φ 1).re ^ ((2 ^ k - 1) * 2) * ((φ 1).re * a (k + 1)) := h4
        _ = (φ 1).re ^ ((2 ^ k - 1) * 2 + 1) * a (k + 1) := h5
        _ = (φ 1).re ^ (2 ^ (k + 1) - 1) * a (k + 1) := by rw [h6]
  
  have hbound : ∀ k, a k ≤ (φ 1).re * ‖L1G.npow μ P' (2 ^ k - 1)‖ := by
    intro k
    have h1 := norm_posPairing_apply_le μ hφ hφc (L1G.toLp μ (L1G.npow μ P' (2 ^ k - 1)))
    rwa [L1G.norm_toLp] at h1
  
  have hfourier : ∀ χ : PontryaginDual G, ‖L1G.fourier μ P' χ‖ ≤ C0 ^ 2 := by
    intro χ
    rw [hP'def, L1G.fourier_mul, L1G.fourier_star, norm_mul, RCLike.norm_conj]
    have h1 : ‖L1G.fourier μ F' χ‖ ≤ C0 := by
      have h2 := ZeroAtInftyContinuousMap.norm_apply_le (L1G.fourierC0 μ F') χ
      rwa [L1G.coe_fourierC0] at h2
    calc ‖L1G.fourier μ F' χ‖ * ‖L1G.fourier μ F' χ‖
        ≤ C0 * C0 := mul_le_mul h1 h1 (norm_nonneg _) hC00
      _ = C0 ^ 2 := (pow_two C0).symm
  
  have hkey : ∀ ε : ℝ, 0 < ε → a 0 ≤ (φ 1).re * (C0 ^ 2 + ε) := by
    intro ε hε
    obtain ⟨N, hN⟩ := L1G.exists_norm_npow_rpow_le μ P' (sq_nonneg C0) hfourier hε
    have hkN : 2 ^ N - 1 ≥ N := by
      have := Nat.lt_two_pow_self (n := N)
      omega
    have h6 := hN (2 ^ N - 1) hkN
    have hone : (1 : ℕ) ≤ 2 ^ N := Nat.two_pow_pos N
    have hcast : ((2 ^ N - 1 : ℕ) : ℝ) + 1 = ((2 ^ N : ℕ) : ℝ) := by
      rw [Nat.cast_sub hone, Nat.cast_one]
      ring
    rw [hcast] at h6
    have hM0 : (0 : ℝ) < ((2 ^ N : ℕ) : ℝ) := by exact_mod_cast Nat.two_pow_pos N
    
    have hyM : ‖L1G.npow μ P' (2 ^ N - 1)‖ ≤ (C0 ^ 2 + ε) ^ (2 ^ N : ℕ) := by
      have h7 : (‖L1G.npow μ P' (2 ^ N - 1)‖ ^ ((1 : ℝ) / ((2 ^ N : ℕ) : ℝ)))
            ^ (((2 ^ N : ℕ) : ℝ)) ≤ (C0 ^ 2 + ε) ^ (((2 ^ N : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) h6 hM0.le
      rw [← Real.rpow_mul (norm_nonneg _), one_div, inv_mul_cancel₀ hM0.ne', Real.rpow_one,
        Real.rpow_natCast] at h7
      exact h7
    have hchain : a 0 ^ (2 ^ N) ≤ ((φ 1).re * (C0 ^ 2 + ε)) ^ (2 ^ N) := by
      calc a 0 ^ (2 ^ N)
          ≤ (φ 1).re ^ (2 ^ N - 1) * a N := hiter N
        _ ≤ (φ 1).re ^ (2 ^ N - 1) * ((φ 1).re * ‖L1G.npow μ P' (2 ^ N - 1)‖) :=
            mul_le_mul_of_nonneg_left (hbound N) (pow_nonneg hCφ0 _)
        _ = (φ 1).re ^ (2 ^ N - 1 + 1) * ‖L1G.npow μ P' (2 ^ N - 1)‖ := by
            rw [pow_succ]
            ring
        _ = (φ 1).re ^ (2 ^ N) * ‖L1G.npow μ P' (2 ^ N - 1)‖ := by
            rw [Nat.sub_add_cancel hone]
        _ ≤ (φ 1).re ^ (2 ^ N) * (C0 ^ 2 + ε) ^ (2 ^ N) :=
            mul_le_mul_of_nonneg_left hyM (pow_nonneg hCφ0 _)
        _ = ((φ 1).re * (C0 ^ 2 + ε)) ^ (2 ^ N) := (mul_pow _ _ _).symm
    exact le_of_pow_le_pow_left₀ (Nat.two_pow_pos N).ne'
      (mul_nonneg hCφ0 (add_nonneg (sq_nonneg C0) hε.le)) hchain
  
  have ha0C : a 0 ≤ (φ 1).re * C0 ^ 2 := by
    refine le_of_forall_pos_le_add fun ε' hε' => ?_
    have hεp : 0 < ε' / ((φ 1).re + 1) := by positivity
    refine (hkey _ hεp).trans ?_
    have h3 : (φ 1).re / ((φ 1).re + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have h2 : (φ 1).re * (ε' / ((φ 1).re + 1)) ≤ ε' := by
      calc (φ 1).re * (ε' / ((φ 1).re + 1))
          = ((φ 1).re / ((φ 1).re + 1)) * ε' := by ring
        _ ≤ 1 * ε' := mul_le_mul_of_nonneg_right h3 hε'.le
        _ = ε' := one_mul ε'
    calc (φ 1).re * (C0 ^ 2 + ε' / ((φ 1).re + 1))
        = (φ 1).re * C0 ^ 2 + (φ 1).re * (ε' / ((φ 1).re + 1)) := by ring
      _ ≤ (φ 1).re * C0 ^ 2 + ε' := by linarith
  
  have hA0 : a 0 = ‖posPairing μ hφ hφc (mulCLM μ (L1star μ F) F)‖ := by
    have h1 : (2 ^ 0 - 1 : ℕ) = 0 := by norm_num
    have h2 : L1G.toLp μ (L1G.npow μ P' (2 ^ 0 - 1)) = mulCLM μ (L1star μ F) F := by
      rw [h1, L1G.npow_zero, hP'def, L1G.toLp_mul, L1G.star_def, L1G.toLp_ofLp, hF'def,
        L1G.toLp_ofLp]
    show ‖posPairing μ hφ hφc (L1G.toLp μ (L1G.npow μ P' (2 ^ 0 - 1)))‖ = _
    rw [h2]
  have hsq := norm_posPairing_sq_le μ hφ hφc F
  have hre_le : (posPairing μ hφ hφc (mulCLM μ (L1star μ F) F)).re ≤ a 0 := by
    rw [hA0]
    exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have hfinal : ‖posPairing μ hφ hφc F‖ ^ 2 ≤ ((φ 1).re * C0) ^ 2 := by
    calc ‖posPairing μ hφ hφc F‖ ^ 2
        ≤ (φ 1).re * (posPairing μ hφ hφc (mulCLM μ (L1star μ F) F)).re := hsq
      _ ≤ (φ 1).re * a 0 := mul_le_mul_of_nonneg_left hre_le hCφ0
      _ ≤ (φ 1).re * ((φ 1).re * C0 ^ 2) := mul_le_mul_of_nonneg_left ha0C hCφ0
      _ = ((φ 1).re * C0) ^ 2 := by ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hCφ0 hC00) hfinal

end FourierBound

section CcAlgebra

theorem _root_.PontryaginDual.ccFourierC0_add {f g : G → ℂ} (hfc : Continuous f)
    (hfs : HasCompactSupport f)
    (hgc : Continuous g) (hgs : HasCompactSupport g) :
    ccFourierC0 μ (f + g) (hfc.add hgc) (hfs.add hgs)
      = ccFourierC0 μ f hfc hfs + ccFourierC0 μ g hgc hgs := by
  ext χ
  rw [_root_.add_apply]
  exact congrFun (fourierTransform_add μ (hfc.integrable_of_hasCompactSupport hfs)
    (hgc.integrable_of_hasCompactSupport hgs)) χ

theorem _root_.PontryaginDual.ccFourierC0_smul (c : ℂ) {f : G → ℂ} (hfc : Continuous f)
    (hfs : HasCompactSupport f) :
    ccFourierC0 μ (c • f) (hfc.const_smul c) (hfs.mono (support_const_smul_subset c f))
      = c • ccFourierC0 μ f hfc hfs := by
  ext χ
  rw [_root_.smul_apply]
  exact congrFun (fourierTransform_smul μ c f) χ

theorem _root_.PontryaginDual.ccFourierC0_zero :
    ccFourierC0 μ (0 : G → ℂ) continuous_const HasCompactSupport.zero = 0 := by
  ext χ
  rw [_root_.zero_apply]
  show fourierTransform μ (0 : G → ℂ) χ = 0
  rw [fourierTransform_apply]
  simp

theorem _root_.PontryaginDual.ccFourierC0_star {f : G → ℂ} (hfc : Continuous f)
    (hfs : HasCompactSupport f) :
    star (ccFourierC0 μ f hfc hfs) = ccFourierC0 μ (mstar f) hfc.mstar hfs.mstar := by
  ext χ
  rw [ZeroAtInftyContinuousMap.star_apply]
  show star (fourierTransform μ f χ) = fourierTransform μ (mstar f) χ
  rw [fourierTransform_mstar μ f χ]
  rfl

theorem toLpCc_add {f g : G → ℂ} (hfc : Continuous f) (hfs : HasCompactSupport f)
    (hgc : Continuous g) (hgs : HasCompactSupport g) :
    toLpCc μ (f + g) (hfc.add hgc) (hfs.add hgs)
      = toLpCc μ f hfc hfs + toLpCc μ g hgc hgs := by
  refine Lp.ext ?_
  filter_upwards [coeFn_toLpCc μ (f + g) (hfc.add hgc) (hfs.add hgs),
    Lp.coeFn_add (toLpCc μ f hfc hfs) (toLpCc μ g hgc hgs),
    coeFn_toLpCc μ f hfc hfs, coeFn_toLpCc μ g hgc hgs] with x h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4]

theorem toLpCc_smul (c : ℂ) {f : G → ℂ} (hfc : Continuous f) (hfs : HasCompactSupport f) :
    toLpCc μ (c • f) (hfc.const_smul c) (hfs.mono (support_const_smul_subset c f))
      = c • toLpCc μ f hfc hfs := by
  refine Lp.ext ?_
  filter_upwards [coeFn_toLpCc μ (c • f) (hfc.const_smul c)
      (hfs.mono (support_const_smul_subset c f)),
    Lp.coeFn_smul c (toLpCc μ f hfc hfs), coeFn_toLpCc μ f hfc hfs] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, Pi.smul_apply, h3]

theorem fourierC0_ofLp_toLpCc (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f) :
    L1G.fourierC0 μ (L1G.ofLp μ (toLpCc μ f hfc hfs)) = ccFourierC0 μ f hfc hfs := by
  ext χ
  show L1G.fourier μ (L1G.ofLp μ (toLpCc μ f hfc hfs)) χ = fourierTransform μ f χ
  rw [L1G.fourier_ofLp_toLpCc μ f hfc hfs]

end CcAlgebra

section BochnerCLM

variable {φ : G → ℂ} (hφ : IsPositiveType φ) (hφc : Continuous φ)

include hφ hφc

theorem posPairing_toLpCc_congr {f g : G → ℂ}
    (hfc : Continuous f) (hfs : HasCompactSupport f)
    (hgc : Continuous g) (hgs : HasCompactSupport g)
    (h : ccFourierC0 μ f hfc hfs = ccFourierC0 μ g hgc hgs) :
    posPairing μ hφ hφc (toLpCc μ f hfc hfs) = posPairing μ hφ hφc (toLpCc μ g hgc hgs) := by
  have hfg : fourierTransform μ f = fourierTransform μ g := by
    have h2 := congrArg (fun v : C₀(PontryaginDual G, ℂ) => ⇑v) h
    simpa only [coe_ccFourierC0] using h2
  have hDae : ⇑(toLpCc μ f hfc hfs - toLpCc μ g hgc hgs) =ᵐ[μ] f - g := by
    filter_upwards [Lp.coeFn_sub (toLpCc μ f hfc hfs) (toLpCc μ g hgc hgs),
      coeFn_toLpCc μ f hfc hfs, coeFn_toLpCc μ g hgc hgs] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, Pi.sub_apply]
  have hzero : L1G.fourierC0 μ (L1G.ofLp μ (toLpCc μ f hfc hfs - toLpCc μ g hgc hgs)) = 0 := by
    ext χ
    rw [_root_.zero_apply]
    show fourierTransform μ ⇑(toLpCc μ f hfc hfs - toLpCc μ g hgc hgs) χ = 0
    calc fourierTransform μ ⇑(toLpCc μ f hfc hfs - toLpCc μ g hgc hgs) χ
        = fourierTransform μ (f - g) χ := by rw [fourierTransform_congr_ae hDae]
      _ = (fourierTransform μ f - fourierTransform μ g) χ := by
          rw [fourierTransform_sub μ (hfc.integrable_of_hasCompactSupport hfs)
            (hgc.integrable_of_hasCompactSupport hgs)]
      _ = fourierTransform μ f χ - fourierTransform μ g χ := rfl
      _ = 0 := by rw [hfg, sub_self]
  have hD : posPairing μ hφ hφc (toLpCc μ f hfc hfs - toLpCc μ g hgc hgs) = 0 := by
    have h1 := norm_posPairing_le_fourier μ hφ hφc
      (toLpCc μ f hfc hfs - toLpCc μ g hgc hgs)
    rw [hzero, norm_zero, mul_zero] at h1
    exact norm_le_zero_iff.mp h1
  rw [map_sub] at hD
  exact sub_eq_zero.mp hD

end BochnerCLM
end MeasureTheory
