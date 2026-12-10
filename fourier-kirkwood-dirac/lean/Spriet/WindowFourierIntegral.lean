module
public import Spriet.WindowPlancherel
public import Spriet.ProfinitePartialFourier

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate Classical ENNReal
namespace Spriet
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable (m : Measure G) [m.IsHaarMeasure] (U : Subgroup G)
  (hc : IsCompact (U : Set G)) (ho : IsOpen (U : Set G))
  (sep : ∀ x y : U, x ≠ y → ∃ χ : U →ₜ* Circle, χ x ≠ χ y)

theorem window_transform_moments (f : Lp ℂ 2 m) (hf : Integrable (fun x => f x) m)
    (c : PacketCoeffs G) :
    let n := windowDualMeasure m U hc ho
    let F := windowPlancherel m U hc ho sep
    (∫ χ, F f χ * conj (dualPacketExpansion m U c χ) ∂n) =
      ∫ χ, groupFourierIntegral m f χ * conj (dualPacketExpansion m U c χ) ∂n := by
  intro n F
  have h := F.inner_map_map (packetLp m U hc ho c) f
  change inner ℂ (windowPlancherel m U hc ho sep (packetLp m U hc ho c)) (F f) = _ at h
  rw [windowPlancherel_packet, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def] at h
  have hp := finite_packet_pairing m U hc ho c.support c Prod.fst Prod.snd hf
  change (∫ χ, groupFourierIntegral m f χ * conj (groupFourierIntegral m _ χ) ∂n) = _ at hp
  rw [← packetExpansion_sum U c, ← dualPacketExpansion_integral m U hc ho] at hp
  refine (integral_congr_ae ?_).trans (h.trans ((integral_congr_ae ?_).trans hp.symm))
  · filter_upwards [dualPacketLp_ae m U hc ho c] with χ hχ
    simp [RCLike.inner_apply,hχ]
  · filter_upwards [packetLp_ae m U hc ho c] with x hx
    simp [RCLike.inner_apply,hx]

/-- On every L¹∩L² input the onto Fourier isometry equals the actual
negative-sign Fourier integral almost everywhere for the calibrated Haar measure. -/
theorem windowPlancherel_integrable (f : Lp ℂ 2 m) (hf : Integrable (fun x => f x) m) :
    windowPlancherel m U hc ho sep f =ᵐ[windowDualMeasure m U hc ho] groupFourierIntegral m f := by
  let D := dualWindow U
  let n := windowDualMeasure m U hc ho
  let H := groupFourierIntegral m f
  let v := windowPlancherel m U hc ho sep f
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  let : SecondCountableTopology (G →ₜ* Circle) :=
    (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  let : n.IsHaarMeasure := windowDualMeasure_haar m U hc ho
  have hmeas : AEStronglyMeasurable H n := by
    have e : Continuous (fun z : (G →ₜ* Circle) × G => conj (z.1 z.2 : ℂ)) :=
      Complex.continuous_conj.comp (continuous_subtype_val.comp continuous_eval)
    exact (hf.aestronglyMeasurable.comp_snd.mul (e.aestronglyMeasurable (μ := n.prod m))).integral_prod_right'
  have hbound (χ : G →ₜ* Circle) : ‖H χ‖ ≤ ∫ x, ‖f x‖ ∂m :=
    norm_integral_le_of_norm_le hf.norm (Filter.Eventually.of_forall fun x => by simp)
  have hs (b : G →ₜ* Circle) : n (packetCoset D b) < ∞ :=
    (packetCoset_compact D (dualWindow_isCompact U ho) b).measure_lt_top
  have hH (b : G →ₜ* Circle) : MemLp H 2 (n.restrict (packetCoset D b)) := by
    let : IsFiniteMeasure (n.restrict (packetCoset D b)) := ⟨by simpa using hs b⟩
    exact MemLp.of_bound hmeas.restrict _ (Filter.Eventually.of_forall hbound)
  have hh : (fun χ => v χ - H χ) =ᵐ[n] 0 := by
    apply coset_moments_unique n D (dualWindow_isCompact U ho) (dualWindow_isOpen U hc)
      evaluationCharacters (fun _ _ h => DFunLike.ne_iff.mp h)
      (fun b => ((Lp.memLp v).restrict _).sub (hH b))
    intro b a
    let E := packetCoset D b
    have he : MeasurableSet E := (packetCoset_open D (dualWindow_isOpen U hc) b).measurableSet
    let : IsFiniteMeasure (n.restrict E) := ⟨by simpa using hs b⟩
    have hi (g : (G →ₜ* Circle) → ℂ) (hg : MemLp g 2 (n.restrict E)) :
        Integrable (fun χ => g χ * conj (χ a : ℂ)) (n.restrict E) :=
      (hg.integrable (by norm_num)).mul_bdd
        (Complex.continuous_conj.comp (continuous_subtype_val.comp (continuous_eval_const a))).aestronglyMeasurable
        (c := 1) (Filter.Eventually.of_forall fun χ => by simp)
    obtain ⟨c,hc'⟩ := dual_packet_preimage m U hc ho b a
    have h := window_transform_moments m U hc ho sep f hf c
    change (∫ χ, v χ * conj (dualPacketExpansion m U c χ) ∂n) = ∫ χ, H χ * conj (dualPacketExpansion m U c χ) ∂n at h
    have hr (g : (G →ₜ* Circle) → ℂ) :
        (∫ χ, g χ * conj (dualPacketExpansion m U c χ) ∂n) = ∫ χ in E, g χ * conj (χ a : ℂ) ∂n := by
      rw [← integral_indicator he]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro χ
      by_cases hm : b⁻¹*χ ∈ D <;> simp [hc', E, packetCoset, D, Set.indicator, hm] at *
    rw [hr,hr] at h
    change (∫ χ in E, (v χ - H χ) * conj (χ a : ℂ) ∂n) = 0
    simp_rw [sub_mul]
    rw [integral_sub (hi _ ((Lp.memLp v).restrict _)) (hi _ (hH b)), h, sub_self]
  exact hh.mono fun χ h => sub_eq_zero.mp h

/-- Unconditional Plancherel with its integral formula when the compact-open subgroup
is totally disconnected. The ambient group may be noncompact and nondiscrete. -/
theorem profiniteWindowPlancherel_integrable [TotallyDisconnectedSpace U]
    (f : Lp ℂ 2 m) (hf : Integrable (fun x => f x) m) :
    profiniteWindowPlancherel m U hc ho f =ᵐ[windowDualMeasure m U hc ho] groupFourierIntegral m f := by
  let : CompactSpace U := isCompact_iff_compactSpace.mp hc
  exact windowPlancherel_integrable m U hc ho profinite_characters_separate f hf
end Spriet
