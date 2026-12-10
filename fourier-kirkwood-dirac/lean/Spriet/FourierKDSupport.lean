module
public import Spriet.CharacteristicSupport
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ComplexConjugate
namespace Spriet

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable (m : Measure G) [m.IsHaarMeasure] 
variable {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 m))

variable (n : Measure (G →ₜ* Circle)) [SFinite n] (F : Lp ℂ 2 m ≃ₗᵢ[ℂ] Lp ℂ 2 n)
  (hInt : ∀ f : Lp ℂ 2 m, Integrable (fun t => f t) m → F f =ᵐ[n] groupFourierIntegral m f)

/-- Position/Fourier KD for a specified Fourier–Plancherel realization on the actual dual. -/
def fourierOperatorKD : HSOperators m b ≃ₗᵢ[ℂ] Lp ℂ 2 (m.prod n) :=
  ((kernelIsometry b).symm.trans (partialKernelUnitary b F)).trans (phaseUnitary _ _ kdPhase_measurable)

omit [T2Space G] in
theorem fourierKD_rows (K : Lp ℂ 2 (m.prod m)) :
      ∀ᵐ x ∂m, ∀ᵐ χ ∂n,
      fourierOperatorKD m b n F (kernelToHS b K) (x,χ) = conj (χ x : ℂ) * conj (F (kernelRow K x) χ) := by
  let L := partialKernelUnitary b F K
  have hphase := Measure.ae_ae_of_ae_prod (phaseUnitary_ae (m.prod n) _ kdPhase_measurable L)
  filter_upwards [hphase,kernelRow_ae L,partialKernelUnitary_row b F K] with x hp hr hF
  rw [hF] at hr
  filter_upwards [hp,hr] with χ hq hχ
  change phaseUnitary (m.prod n) _ kdPhase_measurable (partialKernelUnitary b F ((kernelIsometry b).symm ((kernelIsometry b) K))) (x,χ) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  change phaseUnitary (m.prod n) _ kdPhase_measurable L (x,χ) = _
  rw [hq,Circle.coe_inv_eq_conj,hχ,Complex.conj_conj]

include hInt in
theorem fourierKD_reflection (K : Lp ℂ 2 (m.prod m))
    (hr : ∀ᵐ z ∂m.prod (n),
      conj (fourierOperatorKD m b n F (kernelToHS b K) z) = fourierOperatorKD m b n F (kernelToHS b K) z) :
    ∀ᵐ x ∂m, ∀ᵐ y ∂m, K (x,x^2/y) = conj (K (x,y)) := by
  filter_upwards [fourierKD_rows m b n F K,Measure.ae_ae_of_ae_prod hr,kernelRow_ae K] with x hq hreal hrow
  let f := kernelRow K x
  let a := x^2
  let J := hermitianFlip m f
  have hF : F (translateL2 m a J) = F f := by
    rw [fourier_translateL2 m n F hInt, fourier_hermitianFlip m n F hInt]
    apply Lp.ext
    filter_upwards [hq,hreal,phaseUnitary_ae n _ (evalInv_measurable a) (conjugateLp n (F f)),conjugateLp_ae n (F f)] with χ hh he hp hc
    change conj (fourierOperatorKD m b n F (kernelToHS b K) (x,χ)) = _ at he
    rw [hh,map_mul,Complex.conj_conj,Complex.conj_conj] at he
    rw [hp,hc,Circle.coe_inv_eq_conj]
    change conj ((χ (x^2) : Circle) : ℂ) * conj (F f χ) = _
    rw [map_pow,Circle.coe_pow,map_pow]
    calc conj (χ x : ℂ)^2 * conj (F f χ) = conj (χ x : ℂ) * (conj (χ x : ℂ)*conj (F f χ)) := by ring
      _ = conj (χ x : ℂ) * ((χ x : ℂ) * F f χ) := congrArg ((conj (χ x : ℂ)) * ·) he.symm
      _ = F f χ := by rw [← mul_assoc,← Circle.coe_inv_eq_conj,← Circle.coe_mul,inv_mul_cancel,Circle.coe_one,one_mul]
  have heq := F.injective hF
  have ht := translateL2_ae m a J
  rw [heq] at ht
  have hJ := hermitianFlip_ae m f
  have mp := measurePreserving_mul_left m a⁻¹
  have mi := (Measure.measurePreserving_inv m).comp mp
  filter_upwards [ht,mp.quasiMeasurePreserving.ae hJ,mi.quasiMeasurePreserving.ae hrow,hrow] with y hy hj hy' h
  change f y = J (a⁻¹*y) at hy
  change J (a⁻¹*y) = conj (f (a⁻¹*y)⁻¹) at hj
  change f (a⁻¹*y)⁻¹ = conj (K (x,(a⁻¹*y)⁻¹)) at hy'
  change f y = conj (K (x,y)) at h
  rw [hy,hj,hy',Complex.conj_conj] at h
  simpa only [mul_inv_rev,inv_inv,div_eq_mul_inv,mul_comm,a] using h
omit [BorelSpace (G →ₜ* Circle)] in
theorem fourierCharacteristic_rows (K : Lp ℂ 2 (m.prod m)) :
    let L := weylShearUnitary m K
      ∀ᵐ g ∂m, ∀ᵐ χ ∂n,
      operatorCharacteristic m b n F (kernelToHS b K) (g,χ) = conj (F (kernelRow L g) χ) := by
  intro L
  let D := partialKernelUnitary b F L
  filter_upwards [kernelRow_ae D,partialKernelUnitary_row b F L] with g hr hF
  rw [hF] at hr
  filter_upwards [hr] with χ hχ
  change partialKernelUnitary b F (weylShearUnitary m ((kernelIsometry b).symm ((kernelIsometry b) K))) (g,χ) = _
  rw [LinearIsometryEquiv.symm_apply_apply,hχ,Complex.conj_conj]

include hInt in
theorem fourierKD_characteristic_support (A : HSOperators m b)
    (hs : IsSelfAdjoint (hsUnderlying b A))
    (hr : ∀ᵐ z ∂m.prod (n), conj (fourierOperatorKD m b n F A z) = fourierOperatorKD m b n F A z) :
    ∀ᵐ z ∂m.prod (n), z.2 z.1 ≠ 1 → operatorCharacteristic m b n F A z = 0 := by
  let K := (kernelIsometry b).symm A
  have he : kernelToHS b K = A := (kernelIsometry b).apply_symm_apply A
  have hk := (selfAdjoint_iff_kernel m b A).mp hs
  let L := weylShearUnitary m K
  have hfix := row_translate_fixed m L (sheared_kernel_invariant m K hk (fourierKD_reflection m b n F hInt K (he ▸ hr)))
  let : SecondCountableTopology (G →ₜ* Circle) := (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  have hm : IsClosed {z : G × (G →ₜ* Circle) | z.2 z.1 = 1} := isClosed_eq (continuous_eval.comp continuous_swap) continuous_const
  let X := operatorCharacteristic m b n F A
  have hme : MeasurableSet {z : G × (G →ₜ* Circle) | z.2 z.1 ≠ 1 → X z = 0} := by
    convert hm.measurableSet.union (measurableSet_eq_fun (Lp.stronglyMeasurable X).measurable measurable_const) using 1
    ext z
    change (z.2 z.1 ≠ 1 → X z = 0) ↔ z.2 z.1 = 1 ∨ X z = 0
    tauto
  apply (Measure.ae_prod_iff_ae_ae hme).mpr
  · filter_upwards [hfix,fourierCharacteristic_rows m b n F K] with g hg hχ
    let f := kernelRow L g
    have hh := fourier_translateL2 m n F hInt g f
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
    change operatorCharacteristic m b n F A (g,χ) = 0
    rw [← he,hw]
    change conj (F f χ) = 0
    rw [hz,map_zero]

end Spriet
