module
public import Spriet.FourierKDSupport
public import Pontryagin.Plancherel
@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace Spriet
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable (m : Measure G) [m.IsHaarMeasure]

abbrev dualHomMeasurable : MeasurableSpace (PontryaginDual G) := ‹MeasurableSpace (G →ₜ* Circle)›

attribute [local instance] dualHomMeasurable

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem dualHomBorel : BorelSpace (PontryaginDual G) := ‹BorelSpace (G →ₜ* Circle)›

attribute [local instance] dualHomBorel

/-- The normalized Haar measure on the actual character group, paired to the input Haar measure. -/
abbrev sprietDualHaar : Measure (G →ₜ* Circle) := dualHaar m

instance sprietDualHaar_isHaar : (sprietDualHaar m).IsHaarMeasure := dualHaar_isHaarMeasure m

instance sprietDualHaar_sigmaFinite : SigmaFinite (sprietDualHaar m) := by
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  let : SecondCountableTopology (G →ₜ* Circle) := (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  infer_instance

/-- The negative-sign Fourier transform as an onto whole-space isometry. -/
def fourierPlancherel : Lp ℂ 2 m ≃ₗᵢ[ℂ] Lp ℂ 2 (sprietDualHaar m) :=
  LinearIsometryEquiv.ofSurjective (plancherelLI m) (surjective_plancherelLI m)

theorem fourierPlancherel_integral (f : Lp ℂ 2 m) (hi : Integrable (fun t => f t) m) :
    fourierPlancherel m f =ᵐ[sprietDualHaar m] groupFourierIntegral m f := by
  change plancherelLI m f =ᵐ[dualHaar m] PontryaginDual.fourierTransform m f
  have h := plancherelLI_memLp_toLp m hi (Lp.memLp f)
  rw [Lp.toLp_coeFn] at h
  rw [h]
  exact MemLp.coeFn_toLp _
end Spriet
