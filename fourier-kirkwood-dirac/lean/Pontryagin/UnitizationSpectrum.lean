module
/- Copyright (c) 2026 The pontryagin contributors. Apache License 2.0.
Modified for Lean 4.36.0. See PONTRYAGIN-NOTICE.md and LICENSE-PONTRYAGIN.txt. -/

public import Pontryagin.Spectrum
public import Mathlib.Analysis.Normed.Algebra.UnitizationL1
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology WeakDual WeakDual.CharacterSpace
open scoped ComplexConjugate ENNReal NNReal

namespace MeasureTheory

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

namespace L1G

noncomputable instance : NormedCommRing (WithLp 1 (Unitization ℂ (L1G μ))) :=
  { (inferInstance : NormedRing (WithLp 1 (Unitization ℂ (L1G μ)))) with
    mul_comm := fun x y => by
      rw [WithLp.ext_iff, WithLp.unitization_mul, WithLp.unitization_mul]
      exact mul_comm _ _ }

def unitizationInrCLM : L1G μ →L[ℂ] WithLp 1 (Unitization ℂ (L1G μ)) :=
  LinearMap.mkContinuous
    ((WithLp.linearEquiv 1 ℂ (Unitization ℂ (L1G μ))).symm.toLinearMap.comp
      (Unitization.inrHom ℂ ℂ (L1G μ)))
    1
    (fun x => by
      rw [one_mul]
      exact le_of_eq (WithLp.unitization_norm_inr x))

@[simp]
theorem unitizationInrCLM_apply (x : L1G μ) :
    unitizationInrCLM μ x = WithLp.toLp 1 (x : Unitization ℂ (L1G μ)) := rfl

theorem toLp_inr_mul (x y : L1G μ) :
    WithLp.toLp 1 ((x : Unitization ℂ (L1G μ))) * WithLp.toLp 1 ((y : Unitization ℂ (L1G μ)))
      = WithLp.toLp 1 (((x * y : L1G μ) : Unitization ℂ (L1G μ))) := by
  rw [WithLp.ext_iff, WithLp.unitization_mul]
  exact (Unitization.inr_mul ℂ x y).symm

def npow (F : L1G μ) : ℕ → L1G μ
  | 0 => F
  | n + 1 => F * npow F n

@[simp]
theorem npow_zero (F : L1G μ) : npow μ F 0 = F := rfl

@[simp]
theorem npow_succ (F : L1G μ) (n : ℕ) : npow μ F (n + 1) = F * npow μ F n := rfl

theorem toLp_inr_npow (F : L1G μ) (n : ℕ) :
    WithLp.toLp 1 ((npow μ F n : L1G μ) : Unitization ℂ (L1G μ))
      = WithLp.toLp 1 ((F : Unitization ℂ (L1G μ))) ^ (n + 1) := by
  induction n with
  | zero => rw [pow_one]; rfl
  | succ n ih =>
    calc WithLp.toLp 1 ((npow μ F (n + 1) : L1G μ) : Unitization ℂ (L1G μ))
        = WithLp.toLp 1 (((F * npow μ F n : L1G μ) : Unitization ℂ (L1G μ))) := rfl
      _ = WithLp.toLp 1 ((F : Unitization ℂ (L1G μ)))
            * WithLp.toLp 1 ((npow μ F n : L1G μ) : Unitization ℂ (L1G μ)) :=
          (toLp_inr_mul μ F (npow μ F n)).symm
      _ = WithLp.toLp 1 ((F : Unitization ℂ (L1G μ)))
            * WithLp.toLp 1 ((F : Unitization ℂ (L1G μ))) ^ (n + 1) := by rw [ih]
      _ = WithLp.toLp 1 ((F : Unitization ℂ (L1G μ))) ^ (n + 1 + 1) :=
          (pow_succ' _ _).symm

theorem spectrum_unitization_subset (F : L1G μ) :
    spectrum ℂ (WithLp.toLp 1 ((F : Unitization ℂ (L1G μ))))
      ⊆ insert (0 : ℂ) (Set.range (fourier μ F)) := by
  intro z hz
  obtain ⟨Φ, hΦ⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.mp hz
  by_cases hψ0 : ∀ x : L1G μ, Φ (WithLp.toLp 1 ((x : Unitization ℂ (L1G μ)))) = 0
  · refine Set.mem_insert_iff.mpr (Or.inl ?_)
    rw [← hΦ]
    exact hψ0 F
  · push Not at hψ0
    obtain ⟨x₀, hx₀⟩ := hψ0
    
    set ψ : L1G μ →L[ℂ] ℂ := (toCLM Φ).comp (unitizationInrCLM μ) with hψdef
    have hψapply : ∀ x : L1G μ,
        ψ x = Φ (WithLp.toLp 1 ((x : Unitization ℂ (L1G μ)))) := fun x => rfl
    have hψne : ψ ≠ 0 := fun h => hx₀ (by rw [← hψapply x₀, h]; simp)
    have hψmul : ∀ x y : L1G μ, ψ (x * y) = ψ x * ψ y := by
      intro x y
      rw [hψapply, hψapply, hψapply, ← toLp_inr_mul μ x y]
      exact map_mul Φ _ _
    obtain ⟨χ, hχ, -⟩ := characterSpace_exists_char μ
      (⟨ψ, hψne, hψmul⟩ : characterSpace ℂ (L1G μ))
    refine Set.mem_insert_iff.mpr (Or.inr ⟨χ, ?_⟩)
    rw [← hΦ, ← hψapply F]
    exact (hχ F).symm

theorem spectralRadius_unitization_le (F : L1G μ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ χ : PontryaginDual G, ‖fourier μ F χ‖ ≤ C) :
    spectralRadius ℂ (WithLp.toLp 1 ((F : Unitization ℂ (L1G μ)))) ≤ ENNReal.ofReal C := by
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun z hz => ?_
  rcases Set.mem_insert_iff.mp (spectrum_unitization_subset μ F hz) with rfl | ⟨χ, rfl⟩
  · simp
  · have h1 : ‖fourier μ F χ‖₊ ≤ C.toNNReal := by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal C hC]
      exact h χ
    calc (‖fourier μ F χ‖₊ : ℝ≥0∞) ≤ (C.toNNReal : ℝ≥0∞) := ENNReal.coe_le_coe.mpr h1
      _ = ENNReal.ofReal C := rfl

theorem exists_norm_npow_rpow_le (F : L1G μ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ χ : PontryaginDual G, ‖fourier μ F χ‖ ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ‖npow μ F n‖ ^ ((1 : ℝ) / ((n : ℝ) + 1)) ≤ C + ε := by
  have hsr : spectralRadius ℂ (WithLp.toLp 1 ((F : Unitization ℂ (L1G μ))))
      ≤ ENNReal.ofReal C := spectralRadius_unitization_le μ F hC h
  have hlt : spectralRadius ℂ (WithLp.toLp 1 ((F : Unitization ℂ (L1G μ))))
      < ENNReal.ofReal (C + ε) :=
    lt_of_le_of_lt hsr ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (lt_add_of_pos_right C hε))
  have hg := spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius
    (WithLp.toLp 1 ((F : Unitization ℂ (L1G μ))))
  have hev := hg.eventually_lt_const hlt
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn => ?_⟩
  have h1 : (‖WithLp.toLp 1 ((F : Unitization ℂ (L1G μ))) ^ (n + 1)‖₊ : ℝ≥0∞)
      ^ (1 / ((n + 1 : ℕ) : ℝ)) ≤ ENNReal.ofReal (C + ε) :=
    (hN (n + 1) (le_trans hn (Nat.le_succ n))).le
  rw [← toLp_inr_npow μ F n, WithLp.unitization_nnNorm_inr] at h1
  have hexp : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
  rw [← ENNReal.coe_rpow_of_nonneg _ hexp,
    show ENNReal.ofReal (C + ε) = (((C + ε).toNNReal : ℝ≥0) : ℝ≥0∞) from rfl,
    ENNReal.coe_le_coe] at h1
  have h2 := NNReal.coe_le_coe.mpr h1
  rw [NNReal.coe_rpow, coe_nnNorm, Real.coe_toNNReal _ (by positivity)] at h2
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [hcast] at h2
  exact h2

end L1G

end MeasureTheory
