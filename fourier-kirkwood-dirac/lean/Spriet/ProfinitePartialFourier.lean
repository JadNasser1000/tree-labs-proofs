module
public import Spriet.CompactFourierMeasure
public import Spriet.KernelFourier
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ComplexConjugate ENNReal
namespace Spriet

/-- On a profinite group the partial operator of the kernel construction is concretely
realized on the actual dual with the positive Fourier sign on almost every kernel row. -/
theorem profinite_partial_fourier {X G : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
    [SecondCountableTopology G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)] (m : Measure G) [m.IsHaarMeasure] :
    ∃ P : Lp ℂ 2 (μ.prod m) ≃ₗᵢ[ℂ] Lp ℂ 2 (μ.prod (compactDualMeasure m)),
      ∀ K : Lp ℂ 2 (μ.prod m), ∀ᵐ x ∂μ, ∀ᵐ χ ∂compactDualMeasure m,
        P K (x, χ) = ∫ y, K (x, y) * (χ y : ℂ) ∂m := by
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  let : SecondCountableTopology (G →ₜ* Circle) :=
    (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  obtain ⟨hm, F, hF⟩ := profinite_fourier_plancherel m
  let : (compactDualMeasure m).IsHaarMeasure := hm
  obtain ⟨w, hw, ⟨b⟩⟩ := exists_countable_l2_basis (ν := m)
  let : Countable w := hw
  refine ⟨partialKernelUnitary b F, fun K => ?_⟩
  have h := partialFourier_integrable_rows b F (fun f _ => Filter.Eventually.of_forall (hF f)) K
  filter_upwards [h, kernelRow_ae K, (Lp.aestronglyMeasurable K).prodMk_left] with x hx hr hmeas
  apply hx
  have hi := memLp_one_iff_integrable.mp ((Lp.memLp (kernelRow K x)).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  exact hi.norm.mono' hmeas (hr.mono fun y hy => by simp [hy])
end Spriet
