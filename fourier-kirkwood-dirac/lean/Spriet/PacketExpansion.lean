module
public import Spriet.FinitePacketSpan
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Analysis.Normed.Operator.Extend

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate Classical
namespace Spriet
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable (m : Measure G) [m.IsHaarMeasure] (U : Subgroup G)
  (hc : IsCompact (U : Set G)) (ho : IsOpen (U : Set G))

abbrev PacketCoeffs (G : Type*) [CommGroup G] [TopologicalSpace G] := (G × (G →ₜ* Circle)) →₀ ℂ

def rawPacket (z : G × (G →ₜ* Circle)) (x : G) : ℂ :=
  if z.1⁻¹*x ∈ U then (z.2 x : ℂ) else 0

def packetExpansion : PacketCoeffs G →ₗ[ℂ] (G → ℂ) :=
  Finsupp.linearCombination ℂ (rawPacket U)

def dualPacketExpansion : PacketCoeffs G →ₗ[ℂ] ((G →ₜ* Circle) → ℂ) :=
  Finsupp.linearCombination ℂ (fun z => groupFourierIntegral m (rawPacket U z))

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)] in
theorem packetExpansion_sum (c : PacketCoeffs G) :
    packetExpansion U c = packetSum U c.support c Prod.fst Prod.snd := by
  ext x
  simp [packetExpansion, Finsupp.linearCombination_apply, Finsupp.sum, packetSum, rawPacket,
    Finset.sum_apply]

include hc ho in
omit [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace G] [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)] in
theorem dualPacketExpansion_integral (c : PacketCoeffs G) :
    dualPacketExpansion m U c = groupFourierIntegral m (packetExpansion U c) := by
  ext χ
  rw [packetExpansion_sum]
  change _ = ∫ x, (∑ i ∈ c.support, c i * rawPacket U i x) * conj (χ x : ℂ) ∂m
  simp_rw [Finset.sum_mul, mul_assoc]
  have hi (i : G × (G →ₜ* Circle)) : Integrable (fun x => c i * (rawPacket U i x * conj (χ x : ℂ))) m :=
    ((packet_integrable m U hc ho i.1 i.2).mul_bdd
      (Complex.continuous_conj.comp (continuous_subtype_val.comp χ.continuous)).aestronglyMeasurable
      (c := 1) (Filter.Eventually.of_forall fun x => by change ‖conj (χ x : ℂ)‖ ≤ 1; simp)).const_mul _
  rw [integral_finsetSum c.support (fun i _ => hi i)]
  simp [dualPacketExpansion, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
    groupFourierIntegral, integral_const_mul]

/-- Lift an actual-function linear map with square-integrable values to its L² classes. -/
def expansionToLp {A X : Type*} [AddCommGroup A] [Module ℂ A] [MeasurableSpace X]
    (k : Measure X) (L : A →ₗ[ℂ] (X → ℂ)) (h : ∀ z, MemLp (L z) 2 k) : A →ₗ[ℂ] Lp ℂ 2 k where
  toFun z := (h z).toLp (L z)
  map_add' a b := by simp only [map_add, ← MemLp.toLp_add]
  map_smul' c a := by simp only [map_smul, RingHom.id_apply, ← MemLp.toLp_const_smul]

def packetLp : PacketCoeffs G →ₗ[ℂ] Lp ℂ 2 m :=
  expansionToLp m (packetExpansion U) fun c => by
    rw [packetExpansion_sum]
    exact (finite_packet_memLp m U hc ho c.support c Prod.fst Prod.snd).1

def dualPacketLp : PacketCoeffs G →ₗ[ℂ] Lp ℂ 2 (windowDualMeasure m U hc ho) :=
  expansionToLp _ (dualPacketExpansion m U) fun c => by
    rw [dualPacketExpansion_integral m U hc ho, packetExpansion_sum]
    exact (finite_packet_memLp m U hc ho c.support c Prod.fst Prod.snd).2

theorem packetLp_norm (c : PacketCoeffs G) :
    ‖dualPacketLp m U hc ho c‖ = ‖packetLp m U hc ho c‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [l2_norm_sq_integral, l2_norm_sq_integral]
  have hs := (finite_packet_memLp m U hc ho c.support c Prod.fst Prod.snd)
  have h := finite_packet_parseval m U hc ho c.support c Prod.fst Prod.snd
  rw [← packetExpansion_sum U c] at hs h
  refine Eq.trans (integral_congr_ae ?_) (h.trans (integral_congr_ae ?_))
  · have e : dualPacketLp m U hc ho c =ᵐ[windowDualMeasure m U hc ho] dualPacketExpansion m U c :=
      (show MemLp (dualPacketExpansion m U c) 2 _ by rw [dualPacketExpansion_integral m U hc ho]; exact hs.2).coeFn_toLp
    rw [dualPacketExpansion_integral m U hc ho] at e
    exact e.mono fun _ hx => congrArg (fun z : ℂ => ‖z‖^2) hx
  · have e : packetLp m U hc ho c =ᵐ[m] packetExpansion U c := hs.1.coeFn_toLp
    exact e.symm.mono fun _ hx => congrArg (fun z : ℂ => ‖z‖^2) hx
end Spriet
