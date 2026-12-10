module
public import Spriet.KDReflection
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ComplexConjugate
namespace Spriet
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable (m : Measure G) [m.IsHaarMeasure] (W : OpenWindows G)
variable {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 m))

omit [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)] in
theorem sheared_kernel_invariant (K : Lp ℂ 2 (m.prod m))
    (hs : ∀ᵐ z ∂m.prod m, K z.swap = conj (K z))
    (hr : ∀ᵐ x ∂m, ∀ᵐ y ∂m, K (x,x^2/y) = conj (K (x,y))) :
    ∀ᵐ z ∂m.prod m, weylShearUnitary m K (z.1,z.2/z.1) = weylShearUnitary m K z := by
  have hk := (Lp.stronglyMeasurable K).measurable
  have hprod : ∀ᵐ z ∂m.prod m, K (z.1,z.1^2/z.2) = conj (K z) := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (hk.comp (measurable_fst.prodMk ((measurable_fst.pow_const 2).div measurable_snd))) (Complex.continuous_conj.measurable.comp hk))).mpr hr
  let M := measurePreserving_prod_div m m
  let N := weylShear_preserving m
  have hL := weylShearUnitary_ae m K
  filter_upwards [N.quasiMeasurePreserving.ae hprod,(N.comp M).quasiMeasurePreserving.ae hs,
    hL,M.quasiMeasurePreserving.ae hL] with z h₁ h₂ hz hz'
  change K (z.2/z.1,(z.2/z.1)^2/z.2) = conj (K (z.2/z.1,z.2)) at h₁
  change K (z.2/z.1,(z.2/z.1)/z.1) = conj (K ((z.2/z.1)/z.1,z.2/z.1)) at h₂
  change weylShearUnitary m K (z.1,z.2/z.1) = K ((z.2/z.1)/z.1,z.2/z.1) at hz'
  rw [show (z.2/z.1)^2/z.2 = (z.2/z.1)/z.1 by rw [pow_two,mul_div_assoc,div_div_cancel_left]; simp only [div_eq_mul_inv],h₂] at h₁
  exact hz'.trans ((starRingEnd ℂ).injective h₁) |>.trans hz.symm

omit [T2Space G] [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)] in
theorem row_translate_fixed (L : Lp ℂ 2 (m.prod m))
    (h : ∀ᵐ z ∂m.prod m, L (z.1,z.2/z.1) = L z) :
    ∀ᵐ g ∂m, translateL2 m g (kernelRow L g) = kernelRow L g := by
  filter_upwards [Measure.ae_ae_of_ae_prod h,kernelRow_ae L] with g hg hr
  apply Lp.ext
  filter_upwards [translateL2_ae m g (kernelRow L g), hr,
    (measurePreserving_mul_left m g⁻¹).quasiMeasurePreserving.ae hr,hg] with t ht h₁ h₂ he
  change translateL2 m g (kernelRow L g) t = kernelRow L g (g⁻¹*t) at ht
  change kernelRow L g (g⁻¹*t) = conj (L (g,g⁻¹*t)) at h₂
  change L (g,t/g) = L (g,t) at he
  rw [show t/g = g⁻¹*t by simp [div_eq_mul_inv,mul_comm]] at he
  exact ht.trans (h₂.trans ((congrArg (starRingEnd ℂ) he).trans h₁.symm))

theorem compactOpenCharacteristic_rows (K : Lp ℂ 2 (m.prod m)) :
    let L := weylShearUnitary m K
    let F := compactOpenPlancherel m W
    ∀ᵐ g ∂m, ∀ᵐ χ ∂windowDualMeasure m W.1 W.2.1 W.2.2,
      compactOpenCharacteristic m W b (kernelToHS b K) (g,χ) = conj (F (kernelRow L g) χ) := by
  intro L F
  let n := windowDualMeasure m W.1 W.2.1 W.2.2
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  let : SecondCountableTopology (G →ₜ* Circle) := (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  let : n.IsHaarMeasure := windowDualMeasure_haar m W.1 W.2.1 W.2.2
  let D := partialKernelUnitary b F L
  filter_upwards [kernelRow_ae D,partialKernelUnitary_row b F L] with g hr hF
  rw [hF] at hr
  filter_upwards [hr] with χ hχ
  change partialKernelUnitary b F (weylShearUnitary m ((kernelIsometry b).symm ((kernelIsometry b) K))) (g,χ) = _
  rw [LinearIsometryEquiv.symm_apply_apply,hχ,Complex.conj_conj]

theorem kdReal_characteristic_support (A : HSOperators m b)
    (hs : IsSelfAdjoint (hsUnderlying b A))
    (hr : ∀ᵐ z ∂m.prod (windowDualMeasure m W.1 W.2.1 W.2.2), conj (compactOpenKD m W b A z) = compactOpenKD m W b A z) :
    ∀ᵐ z ∂m.prod (windowDualMeasure m W.1 W.2.1 W.2.2), z.2 z.1 ≠ 1 → compactOpenCharacteristic m W b A z = 0 := by
  let K := (kernelIsometry b).symm A
  have he : kernelToHS b K = A := (kernelIsometry b).apply_symm_apply A
  have hk := (selfAdjoint_iff_kernel m b A).mp hs
  let L := weylShearUnitary m K
  have hfix := row_translate_fixed m L (sheared_kernel_invariant m K hk (kd_reality_kernel_reflection m W b K (he ▸ hr)))
  let n := windowDualMeasure m W.1 W.2.1 W.2.2
  let F := compactOpenPlancherel m W
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  let : SecondCountableTopology (G →ₜ* Circle) := (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  let : n.IsHaarMeasure := windowDualMeasure_haar m W.1 W.2.1 W.2.2
  have hm : IsClosed {z : G × (G →ₜ* Circle) | z.2 z.1 = 1} := isClosed_eq (continuous_eval.comp continuous_swap) continuous_const
  let X := compactOpenCharacteristic m W b A
  have hme : MeasurableSet {z : G × (G →ₜ* Circle) | z.2 z.1 ≠ 1 → X z = 0} := by
    convert hm.measurableSet.union (measurableSet_eq_fun (Lp.stronglyMeasurable X).measurable measurable_const) using 1
    ext z
    change (z.2 z.1 ≠ 1 → X z = 0) ↔ z.2 z.1 = 1 ∨ X z = 0
    tauto
  apply (Measure.ae_prod_iff_ae_ae hme).mpr
  · filter_upwards [hfix,compactOpenCharacteristic_rows m W b K] with g hg hχ
    let f := kernelRow L g
    have hh := fourier_translateL2 m n F (compactOpenPlancherel_integral m W) g f
    rw [hg] at hh
    have hp := phaseUnitary_ae n _ (evalInv_measurable g) (F f)
    rw [← hh] at hp
    filter_upwards [hp,hχ] with χ hc hw
    intro hne
    have hz : F f χ = 0 := by
      have e : ((χ g)⁻¹ : Circle) ≠ 1 := fun h => hne (inv_eq_one.mp h)
      have e' : (((χ g)⁻¹ : Circle) : ℂ) ≠ 1 := fun h => e (Subtype.ext h)
      by_contra hn
      exact e' ((mul_eq_right₀ hn).mp hc.symm)
    change compactOpenCharacteristic m W b A (g,χ) = 0
    rw [← he,hw]
    change conj (F f χ) = 0
    rw [hz,map_zero]

end Spriet
