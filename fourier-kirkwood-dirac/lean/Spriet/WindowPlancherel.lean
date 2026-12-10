module
public import Spriet.CosetMoments
public import Spriet.PacketExpansion
public import Spriet.WindowConsistency
public import Spriet.ProfiniteSeparation
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate Classical
namespace Spriet
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Characters separating points in the open subgroup suffice to separate all ambient points. -/
theorem open_window_separates (U : Subgroup G) (ho : IsOpen (U : Set G))
    (sep : ∀ x y : U, x ≠ y → ∃ χ : U →ₜ* Circle, χ x ≠ χ y)
    (x y : G) (h : x ≠ y) : ∃ χ : G →ₜ* Circle, χ x ≠ χ y := by
  suffices ∃ χ : G →ₜ* Circle, χ (x/y) ≠ 1 by
    obtain ⟨χ,hχ⟩ := this
    exact ⟨χ, fun he => hχ ((map_div χ x y).trans (div_eq_one.mpr he))⟩
  by_cases hm : x/y ∈ U
  · let u : U := ⟨x/y,hm⟩
    have hu : u ≠ 1 := fun he => h (div_eq_one.mp (congrArg Subtype.val he))
    obtain ⟨ξ,hξ⟩ := sep u 1 hu
    obtain ⟨χ,hχ⟩ := extend_open_character U ho ξ
    exact ⟨χ, fun he => hξ (((hχ u).symm.trans he).trans (map_one ξ).symm)⟩
  · rw [← open_double_annihilator U ho] at hm
    push Not at hm
    obtain ⟨χ,_,hχ⟩ := hm
    exact ⟨χ,hχ⟩

/-- Ambient group elements act as the evaluation characters on the actual dual group. -/
def evaluationCharacters : G →* ((G →ₜ* Circle) →ₜ* Circle) where
  toFun a := ⟨{ toFun := fun χ => χ a, map_one' := rfl, map_mul' := fun _ _ => rfl },
    continuous_eval_const a⟩
  map_one' := by apply ContinuousMonoidHom.ext; intro χ; exact map_one χ
  map_mul' a b := by apply ContinuousMonoidHom.ext; intro χ; exact map_mul χ a b

variable [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable (m : Measure G) [m.IsHaarMeasure] (U : Subgroup G)
  (hc : IsCompact (U : Set G)) (ho : IsOpen (U : Set G))

omit [T2Space G] [SecondCountableTopology G] in
theorem packetLp_ae (c : PacketCoeffs G) :
    packetLp m U hc ho c =ᵐ[m] packetExpansion U c := by
  have h := (finite_packet_memLp m U hc ho c.support c Prod.fst Prod.snd).1
  rw [← packetExpansion_sum U c] at h
  exact h.coeFn_toLp

omit [T2Space G] [SecondCountableTopology G] in
theorem dualPacketLp_ae (c : PacketCoeffs G) :
    dualPacketLp m U hc ho c =ᵐ[windowDualMeasure m U hc ho] dualPacketExpansion m U c := by
  have h := (finite_packet_memLp m U hc ho c.support c Prod.fst Prod.snd).2
  rw [← packetExpansion_sum U c, ← dualPacketExpansion_integral m U hc ho] at h
  exact h.coeFn_toLp

theorem packetLp_dense (sep : ∀ x y : U, x ≠ y → ∃ χ : U →ₜ* Circle, χ x ≠ χ y) :
    DenseRange (packetLp m U hc ho) := by
  apply dense_of_packet_range m U hc ho (MonoidHom.id _) _ (open_window_separates U ho sep)
  intro a b
  refine ⟨Finsupp.single (a,b) 1, ?_⟩
  change _ =ᵐ[m] rawPacket U (a,b)
  simpa only [packetExpansion, Finsupp.linearCombination_single, one_smul] using packetLp_ae m U hc ho (Finsupp.single (a,b) 1)

include hc ho in
omit [T2Space G] [SecondCountableTopology G] in
/-- A reciprocal nonzero scalar converts one actual packet transform into any
prescribed dual-window packet modulated by an evaluation character. -/
theorem dual_packet_preimage (b : G →ₜ* Circle) (a : G) :
    ∃ c : PacketCoeffs G, dualPacketExpansion m U c =
      fun χ => if b⁻¹*χ ∈ dualWindow U then (χ a : ℂ) else 0 := by
  let k : ℂ := (b a⁻¹ : ℂ) * (m.real U : ℂ)
  have hm := windowDualMeasure_mass m U hc ho
  have hr : m.real U * (windowDualMeasure m U hc ho).real (dualWindow U) = 1 := by
    simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_one] using congrArg ENNReal.toReal hm
  have hk : k ≠ 0 := mul_ne_zero (Circle.coe_ne_zero _) (Complex.ofReal_ne_zero.mpr (left_ne_zero_of_mul_eq_one hr))
  refine ⟨Finsupp.single (a⁻¹,b) k⁻¹, ?_⟩
  ext χ
  simp only [dualPacketExpansion, Finsupp.linearCombination_single, Pi.smul_apply, smul_eq_mul]
  change k⁻¹ * (∫ x, (if (a⁻¹)⁻¹ * x ∈ U then (b x : ℂ) else 0) * conj (χ x : ℂ) ∂m) = _
  rw [packet_fourier_integral m U ho.measurableSet]
  have hmem : b*χ⁻¹ ∈ dualWindow U ↔ b⁻¹*χ ∈ dualWindow U := by
    rw [← (dualWindow U).inv_mem_iff (x := b⁻¹*χ)]
    simp [mul_comm]
  by_cases h : b⁻¹*χ ∈ dualWindow U
  · simp only [hmem.mpr h, h, ite_true]
    rw [map_inv χ a, Circle.coe_inv_eq_conj, starRingEnd_self_apply]
    change k⁻¹ * ((b a⁻¹ : ℂ) * (χ a : ℂ) * (m.real U : ℂ)) = _
    calc
      _ = (k⁻¹*k)*(χ a : ℂ) := by dsimp [k]; ring
      _ = _ := by rw [inv_mul_cancel₀ hk, one_mul]
  · simp only [hmem, h, ite_false, mul_zero]

omit [T2Space G] in
theorem dualPacketLp_dense : DenseRange (dualPacketLp m U hc ho) := by
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  let : SecondCountableTopology (G →ₜ* Circle) :=
    (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  let : (windowDualMeasure m U hc ho).IsHaarMeasure := windowDualMeasure_haar m U hc ho
  refine dense_of_packet_range _ (dualWindow U) (dualWindow_isCompact U ho) (dualWindow_isOpen U hc)
    evaluationCharacters _ ?_ ?_
  · intro χ η h
    exact DFunLike.ne_iff.mp h
  intro b a
  obtain ⟨c,hc'⟩ := dual_packet_preimage m U hc ho b a
  refine ⟨c, ?_⟩
  change dualPacketLp m U hc ho c =ᵐ[_] fun χ => if b⁻¹*χ ∈ dualWindow U then (χ a : ℂ) else 0
  rw [← hc']
  exact dualPacketLp_ae m U hc ho c

/-- Whole-space Plancherel extension on the calibrated actual dual. -/
def windowPlancherel (sep : ∀ x y : U, x ≠ y → ∃ χ : U →ₜ* Circle, χ x ≠ χ y) :
    Lp ℂ 2 m ≃ₗᵢ[ℂ] Lp ℂ 2 (windowDualMeasure m U hc ho) :=
  (LinearEquiv.refl ℂ (PacketCoeffs G)).extendOfIsometry _ _ (packetLp_dense m U hc ho sep)
    (dualPacketLp_dense m U hc ho) (packetLp_norm m U hc ho)

theorem windowPlancherel_packet (sep : ∀ x y : U, x ≠ y → ∃ χ : U →ₜ* Circle, χ x ≠ χ y)
    (c : PacketCoeffs G) :
    windowPlancherel m U hc ho sep (packetLp m U hc ho c) = dualPacketLp m U hc ho c :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ _

/-- No separation hypothesis for a totally disconnected compact-open window. -/
def profiniteWindowPlancherel [TotallyDisconnectedSpace U] :
    Lp ℂ 2 m ≃ₗᵢ[ℂ] Lp ℂ 2 (windowDualMeasure m U hc ho) :=
  letI : CompactSpace U := isCompact_iff_compactSpace.mp hc
  windowPlancherel m U hc ho profinite_characters_separate
end Spriet
