module
public import Spriet.WindowKD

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
  (sep : ∀ x y : U, x ≠ y → ∃ χ : U →ₜ* Circle, χ x ≠ χ y)
variable {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 m))

/-- The actual operator-to-KD equivalence for a profinite open subgroup. -/
def profiniteWindowOperatorKD [TotallyDisconnectedSpace U] :
    HSOperators m b ≃ₗᵢ[ℂ] Lp ℂ 2 (m.prod (windowDualMeasure m U hc ho)) :=
  letI : CompactSpace U := isCompact_iff_compactSpace.mp hc
  windowOperatorKD m U hc ho profinite_characters_separate b

/-- The unit-normalized Haar wave packet on a translated, modulated compact-open subgroup. -/
def windowHaarPacket (a : G) (η : G →ₜ* Circle) :=
  packetLp m U hc ho (Finsupp.single (a,η) ((Real.sqrt (m.real U))⁻¹ : ℝ))

omit [T2Space G] [SecondCountableTopology G] in
theorem windowHaarPacket_ae (a : G) (η : G →ₜ* Circle) :
    windowHaarPacket m U hc ho a η =ᵐ[m] fun x =>
      ((Real.sqrt (m.real U))⁻¹ : ℝ) * rawPacket U (a,η) x := by
  filter_upwards [packetLp_ae m U hc ho (Finsupp.single (a,η) ((Real.sqrt (m.real U))⁻¹ : ℝ))] with x hx
  simpa only [windowHaarPacket, packetExpansion, Finsupp.linearCombination_single, Pi.smul_apply, smul_eq_mul] using hx

omit [T2Space G] [SecondCountableTopology G] in
theorem windowHaarPacket_unit (a : G) (η : G →ₜ* Circle) : ‖windowHaarPacket m U hc ho a η‖ = 1 := by
  let M := m.real U
  have hM : 0 < M := lt_of_le_of_ne measureReal_nonneg (compact_open_volume_ne_zero m U hc ho).symm
  have hs := Real.sq_sqrt hM.le
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [l2_norm_sq_integral]
  have he : (fun x => ‖windowHaarPacket m U hc ho a η x‖^2) =ᵐ[m]
      fun x => (Real.sqrt M)⁻¹ ^ 2 * (U : Set G).indicator (fun _ => (1 : ℝ)) (a⁻¹*x) := by
    filter_upwards [windowHaarPacket_ae m U hc ho a η] with x hx
    by_cases h : a⁻¹*x ∈ U <;> simp [hx,rawPacket,h,M,abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [integral_congr_ae he, integral_const_mul, integral_mul_left_eq_self,
    integral_indicator ho.measurableSet, setIntegral_const]
  change (Real.sqrt M)⁻¹ ^ 2 * (M • (1 : ℝ)) = _
  rw [inv_pow, hs]
  simp [hM.ne']

/-- The KD symbol of each normalized packet projector is the indicator of its translated
position and frequency rectangle, for product Haar almost every point. -/
theorem windowHaarPacket_symbol (a : G) (η : G →ₜ* Circle) :
    let v := windowHaarPacket m U hc ho a η
    windowOperatorKD m U hc ho sep b (kernelToHS b (rankKernel v v)) =ᵐ[m.prod (windowDualMeasure m U hc ho)]
      fun z => if a⁻¹*z.1 ∈ U ∧ η*z.2⁻¹ ∈ dualWindow U then (1 : ℂ) else 0 := by
  intro v
  let n := windowDualMeasure m U hc ho
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  let : SecondCountableTopology (G →ₜ* Circle) :=
    (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  let : n.IsHaarMeasure := windowDualMeasure_haar m U hc ho
  let M := m.real U
  let t : ℝ := (Real.sqrt M)⁻¹
  let c : PacketCoeffs G := Finsupp.single (a,η) (t : ℂ)
  let F := windowPlancherel m U hc ho sep
  have hF : F v =ᵐ[n] fun χ => (t : ℂ) * (if η*χ⁻¹ ∈ dualWindow U then
        (η a : ℂ) * conj (χ a : ℂ) * (M : ℂ) else 0) := by
    change windowPlancherel m U hc ho sep (packetLp m U hc ho c) =ᵐ[n] _
    rw [windowPlancherel_packet]
    filter_upwards [dualPacketLp_ae m U hc ho c] with χ hχ
    rw [hχ]
    simp only [c, dualPacketExpansion, Finsupp.linearCombination_single, Pi.smul_apply, smul_eq_mul]
    change (t : ℂ) * (∫ x, (if a⁻¹*x ∈ U then (η x : ℂ) else 0) * conj (χ x : ℂ) ∂m) = _
    rw [packet_fourier_integral m U ho.measurableSet]
  have hM : 0 < M := lt_of_le_of_ne measureReal_nonneg (compact_open_volume_ne_zero m U hc ho).symm
  have ht : (t : ℂ) ^ 2 * (M : ℂ) = 1 := by
    exact_mod_cast (show t^2*M = 1 by rw [show t^2 = M⁻¹ by rw [show t = _ from rfl, inv_pow,Real.sq_sqrt hM.le]]; exact inv_mul_cancel₀ hM.ne')
  filter_upwards [windowKD_rankOne m U hc ho sep b v v,
    (Measure.quasiMeasurePreserving_fst (μ := m) (ν := n)).ae (windowHaarPacket_ae m U hc ho a η),
    (Measure.quasiMeasurePreserving_snd (μ := m) (ν := n)).ae hF] with z hD hx hχ
  change v z.1 = _ at hx
  change F v z.2 = _ at hχ
  change _ = _ at hD
  rw [hD]
  change conj (z.2 z.1 : ℂ) * (v z.1 * conj (F v z.2)) = _
  rw [hx,hχ]
  by_cases hu : a⁻¹*z.1 ∈ U
  · by_cases hd : η*z.2⁻¹ ∈ dualWindow U
    · have he : η (a⁻¹*z.1) = z.2 (a⁻¹*z.1) := mul_inv_eq_one.mp (hd _ hu)
      have hz : η z.1 = η a * z.2 (a⁻¹*z.1) := by rw [← he, ← map_mul, mul_inv_cancel_left]
      have hphase : conj (z.2 z.1 : ℂ) * (η z.1 : ℂ) * conj (η a : ℂ) * (z.2 a : ℂ) = 1 := by
        rw [← Circle.coe_inv_eq_conj,← Circle.coe_inv_eq_conj,← Circle.coe_mul,← Circle.coe_mul,← Circle.coe_mul]
        rw [hz,map_mul,map_inv]
        change (((z.2 z.1)⁻¹ * (η a * ((z.2 a)⁻¹ * z.2 z.1)) * (η a)⁻¹ * z.2 a : Circle) : ℂ) = 1
        exact congrArg (fun q : Circle => (q : ℂ)) (show (z.2 z.1)⁻¹ * (η a * ((z.2 a)⁻¹ * z.2 z.1)) * (η a)⁻¹ * z.2 a = 1 by
          calc
            _ = ((z.2 z.1)⁻¹ * z.2 z.1) * ((η a)⁻¹ * η a) * ((z.2 a)⁻¹ * z.2 a) := by ac_rfl
            _ = 1 := by simp)
      simp only [rawPacket, hu, hd, ite_true, and_self, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
      change _ = (1 : ℂ)
      calc
        _ = ((t : ℂ)^2 * (M : ℂ)) * (conj (z.2 z.1 : ℂ) * (η z.1 : ℂ) * conj (η a : ℂ) * (z.2 a : ℂ)) := by
          change conj (z.2 z.1 : ℂ) * ((t * (η z.1 : ℂ)) * ((t : ℂ) * (conj (η a : ℂ) * (z.2 a : ℂ) * (M : ℂ)))) = _
          ring
        _ = 1 := by rw [ht,hphase,mul_one]
    · simp [rawPacket,hd,hu]
  · simp [rawPacket,hu]
end Spriet
