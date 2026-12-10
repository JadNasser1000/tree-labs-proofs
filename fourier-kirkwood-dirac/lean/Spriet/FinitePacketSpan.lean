module
public import Spriet.PacketPairing
public import Spriet.Kernels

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

/-- A finite combination of translated, modulated indicators for a fixed compact-open subgroup. -/
def packetSum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (a : ι → G) (b : ι → G →ₜ* Circle) (x : G) :=
  ∑ i ∈ s, c i * (if (a i)⁻¹*x ∈ U then (b i x : ℂ) else 0)

omit [T2Space G] [SecondCountableTopology G] in
/-- Two actual Fourier integrals recover each finite packet sum pointwise. Both functions
are integrable with respect to their indicated Haar measures. -/
theorem finite_packet_inversion {ι : Type*} (s : Finset ι) (c : ι → ℂ) (a : ι → G)
    (b : ι → G →ₜ* Circle) :
    let f := packetSum U s c a b
    let n := windowDualMeasure m U hc ho
    Integrable f m ∧ Integrable (groupFourierIntegral m f) n ∧
      ∀ x, (∫ χ, groupFourierIntegral m f χ * (χ x : ℂ) ∂n) = f x := by
  intro f n
  let P := fun (i : ι) (x : G) => if (a i)⁻¹*x ∈ U then (b i x : ℂ) else 0
  have hp (i : ι) : Integrable (P i) m := packet_integrable m U hc ho (a i) (b i)
  have hq (i : ι) : Integrable (groupFourierIntegral m (P i)) n :=
    packet_fourier_integrable m U hc ho (a i) (b i)
  have hd (χ : G →ₜ* Circle) : groupFourierIntegral m f χ =
      ∑ i ∈ s, c i * groupFourierIntegral m (P i) χ := by
    change (∫ x, (∑ i ∈ s, c i * P i x) * conj (χ x : ℂ) ∂m) = _
    simp_rw [Finset.sum_mul, mul_assoc]
    have hi (i : ι) : Integrable (fun x => c i * (P i x * conj (χ x : ℂ))) m :=
      ((hp i).mul_bdd (Complex.continuous_conj.comp (continuous_subtype_val.comp χ.continuous)).aestronglyMeasurable
        (c := 1) (Filter.Eventually.of_forall fun x => by change ‖conj (χ x : ℂ)‖ ≤ 1; rw [Complex.norm_conj]; exact (Circle.norm_coe _).le)).const_mul _
    rw [integral_finsetSum s (fun i _ => hi i)]
    simp only [integral_const_mul, groupFourierIntegral]
  refine ⟨integrable_finsetSum s (fun i _ => (hp i).const_mul (c i)), ?_, ?_⟩
  · exact (integrable_finsetSum s fun i _ => (hq i).const_mul (c i)).congr
      (Filter.Eventually.of_forall fun χ => (hd χ).symm)
  · intro x
    simp_rw [hd, Finset.sum_mul, mul_assoc]
    have hi (i : ι) : Integrable (fun χ => c i * (groupFourierIntegral m (P i) χ * (χ x : ℂ))) n :=
      ((hq i).mul_bdd (continuous_subtype_val.comp (continuous_eval_const x)).aestronglyMeasurable
        (c := 1) (Filter.Eventually.of_forall fun η => (Circle.norm_coe (η x)).le)).const_mul _
    rw [integral_finsetSum s (fun i _ => hi i)]
    simp_rw [integral_const_mul]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (c i * ·) (packet_fourier_inversion m U hc ho (a i) x (b i))

/-- Parseval on the whole finite packet span, tested against an arbitrary L¹ input. -/
theorem finite_packet_pairing {ι : Type*} (s : Finset ι) (c : ι → ℂ) (a : ι → G)
    (b : ι → G →ₜ* Circle) {f : G → ℂ} (hf : Integrable f m) :
    let g := packetSum U s c a b
    let n := windowDualMeasure m U hc ho
    (∫ χ, groupFourierIntegral m f χ * conj (groupFourierIntegral m g χ) ∂n) =
      ∫ x, f x * conj (g x) ∂m := by
  intro g n
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  let : SecondCountableTopology (G →ₜ* Circle) :=
    (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  let : n.IsHaarMeasure := windowDualMeasure_haar m U hc ho
  obtain ⟨_, hi, hinv⟩ := finite_packet_inversion m U hc ho s c a b
  rw [fourier_integral_pairing m n hf hi]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => congrArg (fun t : ℂ => f x * conj t) (hinv x))

omit [T2Space G] [SecondCountableTopology G] in
/-- Both sides of finite packet Parseval are genuine square-integrable functions. -/
theorem finite_packet_memLp {ι : Type*} (s : Finset ι) (c : ι → ℂ) (a : ι → G)
    (b : ι → G →ₜ* Circle) :
    let f := packetSum U s c a b
    MemLp f 2 m ∧ MemLp (groupFourierIntegral m f) 2 (windowDualMeasure m U hc ho) := by
  intro f
  obtain ⟨hf, hF, _⟩ := finite_packet_inversion m U hc ho s c a b
  have bound (x : G) : ‖f x‖ ≤ ∑ i ∈ s, ‖c i‖ := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : (a i)⁻¹*x ∈ U <;> simp [hi]
  have fourierBound (χ : G →ₜ* Circle) : ‖groupFourierIntegral m f χ‖ ≤ ∫ x, ‖f x‖ ∂m := by
    exact norm_integral_le_of_norm_le hf.norm (Filter.Eventually.of_forall fun x => by simp)
  constructor
  · apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
    simpa [pow_two] using hf.norm.mul_bdd hf.norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa using bound x)
  · apply (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mpr
    simpa [pow_two] using hF.norm.mul_bdd hF.norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun χ => by simpa using fourierBound χ)

/-- The squared L² norm of the Fourier integral on each finite packet sum. -/
theorem finite_packet_parseval {ι : Type*} (s : Finset ι) (c : ι → ℂ) (a : ι → G)
    (b : ι → G →ₜ* Circle) :
    let f := packetSum U s c a b
    let n := windowDualMeasure m U hc ho
    (∫ χ, ‖groupFourierIntegral m f χ‖ ^ 2 ∂n) = ∫ x, ‖f x‖ ^ 2 ∂m := by
  intro f n
  have hf := (finite_packet_inversion m U hc ho s c a b).1
  have h := finite_packet_pairing m U hc ho s c a b hf
  change (∫ χ, groupFourierIntegral m f χ * conj (groupFourierIntegral m f χ) ∂n) = ∫ x, f x * conj (f x) ∂m at h
  simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  exact Complex.ofReal_injective (integral_complex_ofReal.symm.trans (h.trans integral_complex_ofReal))
end Spriet
