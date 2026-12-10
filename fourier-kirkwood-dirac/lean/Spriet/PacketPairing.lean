module
public import Spriet.PacketInversion
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate Classical
namespace Spriet
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]

/-- Ordinary Fourier integral, with the conjugate character convention. -/
def groupFourierIntegral (m : Measure G) (f : G → ℂ) (χ : G →ₜ* Circle) :=
  ∫ x, f x * conj (χ x : ℂ) ∂m

omit [IsTopologicalGroup G] in
/-- Fubini's Fourier pairing on L¹ × L¹, prior to any assertion of Plancherel. -/
theorem fourier_integral_pairing [T2Space G] [SecondCountableTopology G] (m : Measure G) [SFinite m] (n : Measure (G →ₜ* Circle)) [SFinite n]
    {f : G → ℂ} {h : (G →ₜ* Circle) → ℂ} (hf : Integrable f m) (hh : Integrable h n) :
    (∫ χ, groupFourierIntegral m f χ * conj (h χ) ∂n) =
      ∫ x, f x * conj (∫ χ, h χ * (χ x : ℂ) ∂n) ∂m := by
  let : SecondCountableTopology (G →ₜ* Circle) :=
    (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  let B := fun (χ : G →ₜ* Circle) (x : G) => f x * conj (χ x : ℂ) * conj (h χ)
  have e : Continuous (fun z : (G →ₜ* Circle) × G => conj (z.1 z.2 : ℂ)) :=
    Complex.continuous_conj.comp (continuous_subtype_val.comp continuous_eval)
  have eh := e.aestronglyMeasurable (μ := n.prod m)
  have hstar : Integrable (fun χ => conj (h χ)) n :=
    hh.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hh.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun _ => by simp)
  have hB : Integrable (Function.uncurry B) (n.prod m) := by
    apply ((hstar.mul_prod hf).mul_bdd eh (c := 1) (Filter.Eventually.of_forall fun _ => by simp)).congr
    exact Filter.Eventually.of_forall fun _ => by dsimp [B, Function.uncurry]; ring
  calc
    _ = ∫ χ, ∫ x, B χ x ∂m ∂n := by simp [B, groupFourierIntegral, integral_mul_const]
    _ = ∫ x, ∫ χ, B χ x ∂n ∂m := integral_integral_swap hB
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [← integral_conj, ← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun χ => by dsimp [B]; rw [map_mul]; ring

omit [LocallyCompactSpace G] [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)] in
/-- Integrability of a translated character bounded on its compact-open support. -/
theorem packet_integrable (m : Measure G) [m.IsHaarMeasure] (U : Subgroup G) (hc : IsCompact (U : Set G))
    (ho : IsOpen (U : Set G)) (a : G) (b : G →ₜ* Circle) :
    Integrable (fun x => if a⁻¹*x ∈ U then (b x : ℂ) else 0) m := by
  let E := (fun x => a⁻¹*x) ⁻¹' (U : Set G)
  have he : MeasurableSet E := ho.measurableSet.preimage (measurable_const_mul _)
  have hm : m E ≠ ⊤ := (measure_preimage_mul m a⁻¹ _).trans_ne hc.measure_lt_top.ne
  change Integrable (E.indicator (fun x => (b x : ℂ))) m
  apply (integrable_indicator_iff he).mpr
  exact (integrableOn_const (C := (1 : ℝ)) hm).mono'
    (continuous_subtype_val.comp b.continuous).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => by simp)

/-- The actual Fourier transform of a packet is integrable on the calibrated dual. -/
theorem packet_fourier_integrable (m : Measure G) [m.IsHaarMeasure] (U : Subgroup G)
    (hc : IsCompact (U : Set G)) (ho : IsOpen (U : Set G)) (a : G) (b : G →ₜ* Circle) :
    Integrable (groupFourierIntegral m (fun x => if a⁻¹*x ∈ U then (b x : ℂ) else 0))
      (windowDualMeasure m U hc ho) := by
  let n := windowDualMeasure m U hc ho
  let : n.IsHaarMeasure := windowDualMeasure_haar m U hc ho
  let D := dualWindow U
  let ε : (G →ₜ* Circle) →ₜ* Circle :=
    { toFun := fun χ => χ a
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_eval_const a }
  have hi := (packet_integrable n D (dualWindow_isCompact U ho) (dualWindow_isOpen U hc) b (ε⁻¹)).const_mul
    ((b a : ℂ) * (m.real U : ℂ))
  apply hi.congr
  filter_upwards [] with χ
  rw [groupFourierIntegral, packet_fourier_integral m U ho.measurableSet]
  have he : b * χ⁻¹ ∈ D ↔ b⁻¹ * χ ∈ D := by
    rw [← D.inv_mem_iff, mul_inv_rev, inv_inv, mul_comm]
  change _ = if b * χ⁻¹ ∈ D then _ else _
  rw [if_congr he rfl rfl]
  by_cases ht : b⁻¹*χ ∈ D
  · simp only [ht, ite_true]
    change (b a : ℂ) * (m.real U : ℂ) * ((χ a)⁻¹ : Circle) = _
    rw [Circle.coe_inv_eq_conj]
    ring
  · simp [ht]

/-- Parseval pairing between an arbitrary L¹ function and each compact-open packet. -/
theorem fourier_pairing_packet [T2Space G] [SecondCountableTopology G] (m : Measure G) [m.IsHaarMeasure] (U : Subgroup G)
    (hc : IsCompact (U : Set G)) (ho : IsOpen (U : Set G))
    {f : G → ℂ} (hf : Integrable f m) (a : G) (b : G →ₜ* Circle) :
    let g := fun x : G => if a⁻¹*x ∈ U then (b x : ℂ) else 0
    (∫ χ, groupFourierIntegral m f χ * conj (groupFourierIntegral m g χ)
      ∂(windowDualMeasure m U hc ho)) = ∫ x, f x * conj (g x) ∂m := by
  intro g
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  let : SecondCountableTopology (G →ₜ* Circle) :=
    (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  let : (windowDualMeasure m U hc ho).IsHaarMeasure := windowDualMeasure_haar m U hc ho
  rw [fourier_integral_pairing m _ hf (packet_fourier_integrable m U hc ho a b)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => congrArg (fun z : ℂ => f x * conj z)
    (packet_fourier_inversion m U hc ho a x b)
end Spriet
