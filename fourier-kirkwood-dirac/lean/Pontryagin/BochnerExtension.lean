module
/- Copyright (c) 2026 The pontryagin contributors. Apache License 2.0.
Modified for Lean 4.36.0. See PONTRYAGIN-NOTICE.md and LICENSE-PONTRYAGIN.txt. -/

public import Pontryagin.BochnerBound
public import Mathlib.Topology.Algebra.IsUniformGroup.Constructions

@[expose] public section
noncomputable section
open Filter Function MeasureTheory Set Topology PontryaginDual
open scoped Pointwise ComplexConjugate ComplexOrder ENNReal NNReal ZeroAtInfty CompactlySupported

namespace MeasureTheory
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
section BochnerCLM
variable {φ : G → ℂ} (hφ : IsPositiveType φ) (hφc : Continuous φ)
include hφ hφc
omit hφ hφc in

def ccFourierSubmodule : Submodule ℂ C₀(PontryaginDual G, ℂ) where
  carrier := {u | ∃ f : G → ℂ, ∃ (hfc : Continuous f) (hfs : HasCompactSupport f),
    u = ccFourierC0 μ f hfc hfs}
  add_mem' := by
    rintro u v ⟨f, hfc, hfs, rfl⟩ ⟨g, hgc, hgs, rfl⟩
    exact ⟨f + g, hfc.add hgc, hfs.add hgs, (ccFourierC0_add μ hfc hfs hgc hgs).symm⟩
  zero_mem' := ⟨0, continuous_const, HasCompactSupport.zero, (ccFourierC0_zero μ).symm⟩
  smul_mem' := by
    rintro c u ⟨f, hfc, hfs, rfl⟩
    exact ⟨c • f, hfc.const_smul c, hfs.mono (support_const_smul_subset c f),
      (ccFourierC0_smul μ c hfc hfs).symm⟩

omit hφ hφc in
theorem coe_ccFourierSubmodule :
    (ccFourierSubmodule μ : Set C₀(PontryaginDual G, ℂ))
      = (ccFourierSubalgebra μ : Set C₀(PontryaginDual G, ℂ)) := rfl

omit hφ hφc in
theorem dense_ccFourierSubmodule :
    Dense (ccFourierSubmodule μ : Set C₀(PontryaginDual G, ℂ)) := by
  rw [coe_ccFourierSubmodule]
  exact dense_ccFourierSubalgebra μ

omit hφ hφc in
theorem denseRange_ccFourierSubtypeL :
    DenseRange ⇑(ccFourierSubmodule μ).subtypeL :=
  (dense_ccFourierSubmodule μ).denseRange_val

omit hφ hφc in
theorem isUniformInducing_ccFourierSubtypeL :
    IsUniformInducing ⇑(ccFourierSubmodule μ).subtypeL :=
  isUniformEmbedding_subtype_val.isUniformInducing

omit hφ hφc in
theorem ccFourierSubmodule_mem_def (u : ccFourierSubmodule μ) :
    ∃ f : G → ℂ, ∃ (hfc : Continuous f) (hfs : HasCompactSupport f),
      (u : C₀(PontryaginDual G, ℂ)) = ccFourierC0 μ f hfc hfs := u.2

omit hφ hφc in

def bochnerRep (u : ccFourierSubmodule μ) : G → ℂ :=
  (ccFourierSubmodule_mem_def μ u).choose

omit hφ hφc in
theorem bochnerRep_continuous (u : ccFourierSubmodule μ) : Continuous (bochnerRep μ u) :=
  (ccFourierSubmodule_mem_def μ u).choose_spec.choose

omit hφ hφc in
theorem bochnerRep_hasCompactSupport (u : ccFourierSubmodule μ) :
    HasCompactSupport (bochnerRep μ u) :=
  (ccFourierSubmodule_mem_def μ u).choose_spec.choose_spec.choose

omit hφ hφc in
theorem ccFourierC0_bochnerRep (u : ccFourierSubmodule μ) :
    (u : C₀(PontryaginDual G, ℂ))
      = ccFourierC0 μ (bochnerRep μ u) (bochnerRep_continuous μ u)
          (bochnerRep_hasCompactSupport μ u) :=
  (ccFourierSubmodule_mem_def μ u).choose_spec.choose_spec.choose_spec

def bochnerVal (u : ccFourierSubmodule μ) : ℂ :=
  posPairing μ hφ hφc (toLpCc μ (bochnerRep μ u) (bochnerRep_continuous μ u)
    (bochnerRep_hasCompactSupport μ u))

theorem bochnerVal_eq (u : ccFourierSubmodule μ) {f : G → ℂ}
    (hfc : Continuous f) (hfs : HasCompactSupport f)
    (h : (u : C₀(PontryaginDual G, ℂ)) = ccFourierC0 μ f hfc hfs) :
    bochnerVal μ hφ hφc u = posPairing μ hφ hφc (toLpCc μ f hfc hfs) :=
  posPairing_toLpCc_congr μ hφ hφc (bochnerRep_continuous μ u)
    (bochnerRep_hasCompactSupport μ u) hfc hfs
    ((ccFourierC0_bochnerRep μ u).symm.trans h)

theorem bochnerVal_add (u v : ccFourierSubmodule μ) :
    bochnerVal μ hφ hφc (u + v) = bochnerVal μ hφ hφc u + bochnerVal μ hφ hφc v := by
  have hsum : ((u + v : ccFourierSubmodule μ) : C₀(PontryaginDual G, ℂ))
      = ccFourierC0 μ (bochnerRep μ u + bochnerRep μ v)
        ((bochnerRep_continuous μ u).add (bochnerRep_continuous μ v))
        ((bochnerRep_hasCompactSupport μ u).add (bochnerRep_hasCompactSupport μ v)) := by
    rw [Submodule.coe_add, ccFourierC0_bochnerRep μ u, ccFourierC0_bochnerRep μ v,
      ← ccFourierC0_add]
  rw [bochnerVal_eq μ hφ hφc (u + v) _ _ hsum, toLpCc_add, map_add]
  rfl

theorem bochnerVal_smul (c : ℂ) (u : ccFourierSubmodule μ) :
    bochnerVal μ hφ hφc (c • u) = c * bochnerVal μ hφ hφc u := by
  have hcu : ((c • u : ccFourierSubmodule μ) : C₀(PontryaginDual G, ℂ))
      = ccFourierC0 μ (c • bochnerRep μ u)
        ((bochnerRep_continuous μ u).const_smul c)
        ((bochnerRep_hasCompactSupport μ u).mono
          (support_const_smul_subset c (bochnerRep μ u))) := by
    rw [Submodule.coe_smul, ccFourierC0_bochnerRep μ u, ← ccFourierC0_smul]
  rw [bochnerVal_eq μ hφ hφc (c • u) _ _ hcu, toLpCc_smul, map_smul]
  rfl

theorem norm_bochnerVal_le (u : ccFourierSubmodule μ) :
    ‖bochnerVal μ hφ hφc u‖ ≤ (φ 1).re * ‖u‖ := by
  have h1 := norm_posPairing_le_fourier μ hφ hφc
    (toLpCc μ (bochnerRep μ u) (bochnerRep_continuous μ u)
      (bochnerRep_hasCompactSupport μ u))
  rw [fourierC0_ofLp_toLpCc, ← ccFourierC0_bochnerRep μ u] at h1
  exact h1

def bochnerSubCLM : ccFourierSubmodule μ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := bochnerVal μ hφ hφc
      map_add' := bochnerVal_add μ hφ hφc
      map_smul' := fun c u => by
        rw [RingHom.id_apply, smul_eq_mul]
        exact bochnerVal_smul μ hφ hφc c u }
    ((φ 1).re) (norm_bochnerVal_le μ hφ hφc)

local instance : IsUniformAddGroup (ccFourierSubmodule μ) :=
  IsUniformInducing.isUniformAddGroup (ccFourierSubmodule μ).subtypeL (isUniformInducing_ccFourierSubtypeL μ)

def bochnerCLM : C₀(PontryaginDual G, ℂ) →L[ℂ] ℂ :=
  ContinuousLinearMap.extend (σ₁₂ := RingHom.id ℂ) (F := ℂ) (E := ccFourierSubmodule μ) (Eₗ := C₀(PontryaginDual G, ℂ)) (bochnerSubCLM μ hφ hφc) (ccFourierSubmodule μ).subtypeL

end BochnerCLM
end MeasureTheory
