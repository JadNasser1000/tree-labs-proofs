module
public import Spriet.NoWindowIncidence
public import Spriet.FullPlancherel
public import Spriet.CompactOpenRealSpan
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Submodule
open scoped Classical ComplexConjugate
namespace Spriet
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable (m : Measure G) [m.IsHaarMeasure]
variable {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 m))

/-- KD on Fourier-paired Haar measure for every second-countable LCA group. -/
def sprietKD := fourierOperatorKD m b (sprietDualHaar m) (fourierPlancherel m)

theorem noWindow_kdReal_eq_zero (hw : ¬ Nonempty (OpenWindows G)) (A : HSOperators m b)
    (hs : IsSelfAdjoint (hsUnderlying b A))
    (hr : ∀ᵐ z ∂m.prod (sprietDualHaar m), conj (sprietKD m b A z) = sprietKD m b A z) : A = 0 :=
  kdReal_eq_zero_of_incidence_null m (sprietDualHaar m) b (fourierPlancherel m) (fourierPlancherel_integral m)
    (noWindow_incidence_null m (sprietDualHaar m) hw) A hs hr

theorem fourierKD_characteristic_reversal (A : HSOperators m b)
    (hs : IsSelfAdjoint (hsUnderlying b A))
    (hr : ∀ᵐ z ∂m.prod (sprietDualHaar m), conj (fourierOperatorKD m b (sprietDualHaar m) (fourierPlancherel m) A z) = fourierOperatorKD m b (sprietDualHaar m) (fourierPlancherel m) A z) :
    ∀ᵐ z ∂m.prod (sprietDualHaar m),
      operatorCharacteristic m b (sprietDualHaar m) (fourierPlancherel m) A z⁻¹ = conj (operatorCharacteristic m b (sprietDualHaar m) (fourierPlancherel m) A z) := by
  let K := (kernelIsometry b).symm A
  have he : kernelToHS b K = A := (kernelIsometry b).apply_symm_apply A
  have hk := (selfAdjoint_iff_kernel m b A).mp hs
  let L := weylShearUnitary m K
  have hi := sheared_kernel_invariant m K hk (fourierKD_reflection m b (sprietDualHaar m) (fourierPlancherel m) (fourierPlancherel_integral m) K (he ▸ hr))
  have hR := sheared_kernel_reverse m K hk hi
  let n := sprietDualHaar m
  let F := fourierPlancherel m
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  let : SecondCountableTopology (G →ₜ* Circle) := (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  let X := operatorCharacteristic m b (sprietDualHaar m) (fourierPlancherel m) A
  have hX := fourierCharacteristic_rows m b n F K
  rw [he] at hX
  have hme := (Lp.stronglyMeasurable X).measurable
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hme.comp measurable_inv) (Complex.continuous_conj.measurable.comp hme))).mpr
  filter_upwards [hX,(Measure.measurePreserving_inv m).quasiMeasurePreserving.ae hX,
    Measure.ae_ae_of_ae_prod hR,kernelRow_ae L,(Measure.measurePreserving_inv m).quasiMeasurePreserving.ae (kernelRow_ae L)] with g hx hxi hrev h₁ h₂
  let f := kernelRow L g
  have heqr : kernelRow L g⁻¹ = conjugateLp m f := by
    apply Lp.ext
    filter_upwards [h₁,h₂,hrev,conjugateLp_ae m f] with t h₁ h₂ hrev hc
    change kernelRow L g⁻¹ t = conj (L (g⁻¹,t)) at h₂
    change L (g⁻¹,t) = conj (L (g,t)) at hrev
    exact h₂.trans ((congrArg (starRingEnd ℂ) hrev).trans ((congrArg (starRingEnd ℂ) h₁).symm.trans hc.symm))
  have hcon := fourier_conjugateLp m n F (fourierPlancherel_integral m) f
  have hval := hermitianFlip_ae n (F f)
  rw [← hcon,← heqr] at hval
  filter_upwards [hx,(Measure.measurePreserving_inv n).quasiMeasurePreserving.ae hxi,
    (Measure.measurePreserving_inv n).quasiMeasurePreserving.ae hval] with χ hx hx' hv
  change X (g,χ) = conj (F f χ) at hx
  change X (g⁻¹,χ⁻¹) = conj (F (kernelRow L g⁻¹) χ⁻¹) at hx'
  change F (kernelRow L g⁻¹) χ⁻¹ = conj (F f (χ⁻¹)⁻¹) at hv
  change X (g⁻¹,χ⁻¹) = conj (X (g,χ))
  rw [hx,hx',hv,inv_inv]

end Spriet
