module
public import Spriet.WindowHaarKD

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate Classical
namespace Spriet.Eq12

/-- Pairing a Hilbert–Schmidt kernel against a rank-one probe recovers a matrix coefficient. -/
theorem kernel_probe {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    (K : Lp ℂ 2 (μ.prod ν)) (p : Lp ℂ 2 μ) (q : Lp ℂ 2 ν) :
    inner ℂ (rankKernel p q) K = inner ℂ p (kernelOperator K q) := by
  rw [L2.inner_def, L2.inner_def,
    integral_prod _ (L2.integrable_inner (𝕜 := ℂ) (rankKernel p q) K)]
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod (rankKernel_ae p q),
    kernelOperator_apply_ae K q] with x hr hk
  rw [RCLike.inner_apply, hk, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [hr] with y hy
  simp only [RCLike.inner_apply, hy, map_mul, Complex.conj_conj]
  ring

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable (m : Measure G) [m.IsHaarMeasure] (U V : Subgroup G)
  (uc : IsCompact (U : Set G)) (uo : IsOpen (U : Set G))
  (vc : IsCompact (V : Set G)) (vo : IsOpen (V : Set G))
  (sep : ∀ x y : V, x ≠ y → ∃ χ : V →ₜ* Circle, χ x ≠ χ y)
variable {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 m))

/-- A position coset of U crossed with a frequency coset of the annihilator of V. -/
def cell (a : G) (η : G →ₜ* Circle) : Set (G × (G →ₜ* Circle)) :=
  {z | a⁻¹ * z.1 ∈ U ∧ η * z.2⁻¹ ∈ dualWindow V}

include uo vc in
omit [T2Space G] in
theorem cell_measurable (a : G) (η : G →ₜ* Circle) : MeasurableSet (cell U V a η) := by
  let : SecondCountableTopology (G →ₜ* Circle) :=
    (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  exact ((uo.preimage (continuous_const.mul continuous_fst)).inter
    ((dualWindow_isOpen V vc).preimage (continuous_const.mul continuous_snd.inv))).measurableSet

/-- An unequal-window rank-one probe has uniform positive KD amplitude on the cell. -/
theorem probe_symbol (hUV : U ≤ V) (a : G) (ha : a ∈ V) (η : G →ₜ* Circle) :
    let p := windowHaarPacket m U uc uo a η
    let q := windowHaarPacket m V vc vo 1 η
    let c : ℝ := (Real.sqrt (m.real U))⁻¹ * ((Real.sqrt (m.real V))⁻¹ * m.real V)
    windowOperatorKD m V vc vo sep b (kernelToHS b (rankKernel p q)) =ᵐ[m.prod (windowDualMeasure m V vc vo)]
      (cell U V a η).indicator (fun _ => (c : ℂ)) := by
  intro p q c
  let n := windowDualMeasure m V vc vo
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  let : SecondCountableTopology (G →ₜ* Circle) :=
    (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  let : n.IsHaarMeasure := windowDualMeasure_haar m V vc vo
  let t := (Real.sqrt (m.real V))⁻¹
  let d : PacketCoeffs G := Finsupp.single (1,η) (t : ℂ)
  let F := windowPlancherel m V vc vo sep
  have hF : F q =ᵐ[n] fun χ => (t : ℂ) * (if η*χ⁻¹ ∈ dualWindow V then (m.real V : ℂ) else 0) := by
    change windowPlancherel m V vc vo sep (packetLp m V vc vo d) =ᵐ[n] _
    rw [windowPlancherel_packet]
    filter_upwards [dualPacketLp_ae m V vc vo d] with χ hχ
    rw [hχ]
    simp only [d, dualPacketExpansion, Finsupp.linearCombination_single, Pi.smul_apply, smul_eq_mul]
    change (t : ℂ) * (∫ x, (if (1 : G)⁻¹*x ∈ V then (η x : ℂ) else 0) * conj (χ x : ℂ) ∂m) = _
    rw [packet_fourier_integral m V vo.measurableSet]
    simp
  filter_upwards [windowKD_rankOne m V vc vo sep b p q,
    (Measure.quasiMeasurePreserving_fst (μ := m) (ν := n)).ae (windowHaarPacket_ae m U uc uo a η),
    (Measure.quasiMeasurePreserving_snd (μ := m) (ν := n)).ae hF] with z hD hx hχ
  change p z.1 = _ at hx
  change F q z.2 = _ at hχ
  rw [hD]
  change conj (z.2 z.1 : ℂ) * (p z.1 * conj (F q z.2)) = _
  rw [hx,hχ]
  by_cases h : a⁻¹*z.1 ∈ U
  · by_cases k : η*z.2⁻¹ ∈ dualWindow V
    · have hv : z.1 ∈ V := by simpa using V.mul_mem ha (hUV h)
      have he : η z.1 = z.2 z.1 := mul_inv_eq_one.mp (k _ hv)
      have hphase : conj (z.2 z.1 : ℂ) * (η z.1 : ℂ) = 1 := by
        rw [he, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
      rw [Set.indicator_of_mem (show z ∈ cell U V a η from ⟨h,k⟩)]
      simp only [rawPacket, h, k, ite_true, map_mul, Complex.conj_ofReal, c, Complex.ofReal_mul]
      calc
        _ = (conj (z.2 z.1 : ℂ) * (η z.1 : ℂ)) * (↑(Real.sqrt (m.real U))⁻¹ * (↑t * ↑(m.real V))) := by ring
        _ = _ := by rw [hphase,one_mul]
    · simp [cell,Set.indicator,rawPacket,h,k]
  · simp [cell,Set.indicator,rawPacket,h]

/-- Unnormalized matrix coefficient of an arbitrary actual operator from its KD density.
There is no global L¹ or trace assumption. -/
theorem probe_coefficient (hUV : U ≤ V) (a : G) (ha : a ∈ V) (η : G →ₜ* Circle)
    (A : HSOperators m b) :
    let p := windowHaarPacket m U uc uo a η
    let q := windowHaarPacket m V vc vo 1 η
    let c : ℝ := (Real.sqrt (m.real U))⁻¹ * ((Real.sqrt (m.real V))⁻¹ * m.real V)
    inner ℂ p (hsUnderlying b A q) =
      (c : ℂ) * ∫ z in cell U V a η, windowOperatorKD m V vc vo sep b A z ∂m.prod (windowDualMeasure m V vc vo) := by
  obtain ⟨K,rfl⟩ := (kernelIsometry b).surjective A
  intro p q c
  let D := windowKernelKD m V vc vo sep b
  let n := windowDualMeasure m V vc vo
  have hsym := probe_symbol m U V uc uo vc vo sep b hUV a ha η
  change D ((kernelIsometry b).symm (kernelIsometry b (rankKernel p q))) =ᵐ[m.prod n] _ at hsym
  rw [LinearIsometryEquiv.symm_apply_apply] at hsym
  rw [kernelIsometry_underlying, ← kernel_probe, ← D.inner_map_map, L2.inner_def]
  change (∫ z, inner ℂ (D (rankKernel p q) z) (D K z) ∂m.prod n) =
    (c : ℂ) * ∫ z in cell U V a η, D ((kernelIsometry b).symm (kernelIsometry b K)) z ∂m.prod n
  rw [LinearIsometryEquiv.symm_apply_apply, ← integral_const_mul, ← integral_indicator (cell_measurable U V uo vc a η)]
  apply integral_congr_ae
  filter_upwards [hsym] with z hz
  rw [hz]
  by_cases h : z ∈ cell U V a η <;> simp [h, RCLike.inner_apply, mul_comm,c]

/-- The overlap scaling of the two lifts is the reciprocal of the probe amplitude. -/
theorem normalized_probe (hUV : U ≤ V) (a : G) (ha : a ∈ V) (η : G →ₜ* Circle)
    (A : HSOperators m b) :
    let p := windowHaarPacket m U uc uo a η
    let q := windowHaarPacket m V vc vo 1 η
    ((Real.sqrt (m.real U) / Real.sqrt (m.real V) : ℝ) : ℂ) * inner ℂ p (hsUnderlying b A q) =
      ∫ z in cell U V a η, windowOperatorKD m V vc vo sep b A z ∂m.prod (windowDualMeasure m V vc vo) := by
  intro p q
  rw [show inner ℂ p (hsUnderlying b A q) = _ from probe_coefficient m U V uc uo vc vo sep b hUV a ha η A, ← mul_assoc]
  have hu : 0 < m.real U := lt_of_le_of_ne measureReal_nonneg (compact_open_volume_ne_zero m U uc uo).symm
  have hv : 0 < m.real V := lt_of_le_of_ne measureReal_nonneg (compact_open_volume_ne_zero m V vc vo).symm
  have h : Real.sqrt (m.real U) / Real.sqrt (m.real V) *
      ((Real.sqrt (m.real U))⁻¹ * ((Real.sqrt (m.real V))⁻¹ * m.real V)) = 1 := by
    field_simp [(Real.sqrt_pos.mpr hu).ne', (Real.sqrt_pos.mpr hv).ne']
    nlinarith [Real.sq_sqrt hv.le]
  rw [← Complex.ofReal_mul, h,Complex.ofReal_one,one_mul]

/-- The cone of nonnegative real complex numbers is preserved by cell integration. -/
theorem cell_integral_positive {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (s : Set X) (hf : ∀ᵐ z ∂μ, 0 ≤ (f z).re ∧ (f z).im = 0) :
    0 ≤ (∫ z in s, f z ∂μ).re ∧ (∫ z in s, f z ∂μ).im = 0 := by
  have h := ae_restrict_of_ae (s := s) hf
  have he : f =ᵐ[μ.restrict s] fun z => ((f z).re : ℂ) := h.mono fun z hz => by
    apply Complex.ext <;> simp [hz.2]
  rw [integral_congr_ae he, integral_complex_ofReal]
  exact ⟨integral_nonneg_of_ae (h.mono fun _ hz => hz.1), rfl⟩

end Spriet.Eq12
