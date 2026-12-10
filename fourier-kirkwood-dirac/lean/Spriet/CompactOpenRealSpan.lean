module
public import Spriet.CharacteristicSupport
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Submodule
open scoped ComplexConjugate
namespace Spriet
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable (m : Measure G) [m.IsHaarMeasure] (W : OpenWindows G)
variable {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 m))

omit [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)] in
theorem sheared_kernel_reverse (K : Lp ℂ 2 (m.prod m))
    (hs : ∀ᵐ z ∂m.prod m, K z.swap = conj (K z))
    (hi : ∀ᵐ z ∂m.prod m, weylShearUnitary m K (z.1,z.2/z.1) = weylShearUnitary m K z) :
    ∀ᵐ z ∂m.prod m, weylShearUnitary m K (z.1⁻¹,z.2) = conj (weylShearUnitary m K z) := by
  let M := measurePreserving_prod_mul_right m m
  let I := (Measure.measurePreserving_inv m).prod (MeasurePreserving.id m)
  let N := weylShear_preserving m
  let L := weylShearUnitary m K
  have hL := weylShearUnitary_ae m K
  filter_upwards [I.quasiMeasurePreserving.ae hL,M.quasiMeasurePreserving.ae hL,
    (N.comp M).quasiMeasurePreserving.ae hs,M.quasiMeasurePreserving.ae hi] with z hI hM hS hT
  change L (z.1⁻¹,z.2) = K (z.2/z.1⁻¹,z.2) at hI
  change L (z.1,z.2*z.1) = K (z.2*z.1/z.1,z.2*z.1) at hM
  change K (z.2*z.1,z.2*z.1/z.1) = conj (K (z.2*z.1/z.1,z.2*z.1)) at hS
  change L (z.1,z.2*z.1/z.1) = L (z.1,z.2*z.1) at hT
  simp only [mul_div_cancel_right,div_inv_eq_mul] at hI hM hS hT
  exact hI.trans (hS.trans (congrArg (starRingEnd ℂ) (hT.trans hM).symm))

theorem kdReal_characteristic_reversal (A : HSOperators m b)
    (hs : IsSelfAdjoint (hsUnderlying b A))
    (hr : ∀ᵐ z ∂m.prod (windowDualMeasure m W.1 W.2.1 W.2.2), conj (compactOpenKD m W b A z) = compactOpenKD m W b A z) :
    ∀ᵐ z ∂m.prod (windowDualMeasure m W.1 W.2.1 W.2.2),
      compactOpenCharacteristic m W b A z⁻¹ = conj (compactOpenCharacteristic m W b A z) := by
  let K := (kernelIsometry b).symm A
  have he : kernelToHS b K = A := (kernelIsometry b).apply_symm_apply A
  have hk := (selfAdjoint_iff_kernel m b A).mp hs
  let L := weylShearUnitary m K
  have hi := sheared_kernel_invariant m K hk (kd_reality_kernel_reflection m W b K (he ▸ hr))
  have hR := sheared_kernel_reverse m K hk hi
  let n := windowDualMeasure m W.1 W.2.1 W.2.2
  let F := compactOpenPlancherel m W
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  let : SecondCountableTopology (G →ₜ* Circle) := (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  let : n.IsHaarMeasure := windowDualMeasure_haar m W.1 W.2.1 W.2.2
  let X := compactOpenCharacteristic m W b A
  have hX := compactOpenCharacteristic_rows m W b K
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
  have hcon := fourier_conjugateLp m n F (compactOpenPlancherel_integral m W) f
  have hval := hermitianFlip_ae n (F f)
  rw [← hcon,← heqr] at hval
  filter_upwards [hx,(Measure.measurePreserving_inv n).quasiMeasurePreserving.ae hxi,
    (Measure.measurePreserving_inv n).quasiMeasurePreserving.ae hval] with χ hx hx' hv
  change X (g,χ) = conj (F f χ) at hx
  change X (g⁻¹,χ⁻¹) = conj (F (kernelRow L g⁻¹) χ⁻¹) at hx'
  change F (kernelRow L g⁻¹) χ⁻¹ = conj (F f (χ⁻¹)⁻¹) at hv
  change X (g⁻¹,χ⁻¹) = conj (X (g,χ))
  rw [hx,hx',hv,inv_inv]

/-- The forward inclusion of Equation (11) for every compact-open group, with
self-adjointness and reality imposed on the actual operator and its position/Fourier symbol. -/
theorem compactOpen_KDReal_mem_realSpan (A : HSOperators m b)
    (hs : IsSelfAdjoint (hsUnderlying b A))
    (hr : ∀ᵐ z ∂m.prod (windowDualMeasure m W.1 W.2.1 W.2.2), conj (compactOpenKD m W b A z) = compactOpenKD m W b A z) :
    A ∈ (span ℝ (range (haarProjectorFamily m b))).topologicalClosure :=
  compactOpen_incidence_synthesis m W b A (kdReal_characteristic_support m W b A hs hr)
    (kdReal_characteristic_reversal m W b A hs hr)
end Spriet
