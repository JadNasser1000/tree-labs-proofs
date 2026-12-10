module
public import Spriet.FourierCovariance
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

theorem compactOpenKD_rows (K : Lp ℂ 2 (m.prod m)) :
    let F := compactOpenPlancherel m W
    ∀ᵐ x ∂m, ∀ᵐ χ ∂windowDualMeasure m W.1 W.2.1 W.2.2,
      compactOpenKD m W b (kernelToHS b K) (x,χ) = conj (χ x : ℂ) * conj (F (kernelRow K x) χ) := by
  intro F
  let n := windowDualMeasure m W.1 W.2.1 W.2.2
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  let : SecondCountableTopology (G →ₜ* Circle) := (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  let : n.IsHaarMeasure := windowDualMeasure_haar m W.1 W.2.1 W.2.2
  let L := partialKernelUnitary b F K
  have hphase := Measure.ae_ae_of_ae_prod (phaseUnitary_ae (m.prod n) _ kdPhase_measurable L)
  filter_upwards [hphase,kernelRow_ae L,partialKernelUnitary_row b F K] with x hp hr hF
  rw [hF] at hr
  filter_upwards [hp,hr] with χ hq hχ
  change phaseUnitary (m.prod n) _ kdPhase_measurable (partialKernelUnitary b F ((kernelIsometry b).symm ((kernelIsometry b) K))) (x,χ) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  change phaseUnitary (m.prod n) _ kdPhase_measurable L (x,χ) = _
  rw [hq,Circle.coe_inv_eq_conj,hχ,Complex.conj_conj]

theorem kd_reality_kernel_reflection (K : Lp ℂ 2 (m.prod m))
    (hr : ∀ᵐ z ∂m.prod (windowDualMeasure m W.1 W.2.1 W.2.2),
      conj (compactOpenKD m W b (kernelToHS b K) z) = compactOpenKD m W b (kernelToHS b K) z) :
    ∀ᵐ x ∂m, ∀ᵐ y ∂m, K (x,x^2/y) = conj (K (x,y)) := by
  let F := compactOpenPlancherel m W
  let n := windowDualMeasure m W.1 W.2.1 W.2.2
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  let : SecondCountableTopology (G →ₜ* Circle) := (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  let : n.IsHaarMeasure := windowDualMeasure_haar m W.1 W.2.1 W.2.2
  filter_upwards [compactOpenKD_rows m W b K,Measure.ae_ae_of_ae_prod hr,kernelRow_ae K] with x hq hreal hrow
  let f := kernelRow K x
  let a := x^2
  let J := hermitianFlip m f
  have hF : F (translateL2 m a J) = F f := by
    rw [fourier_translateL2 m n F (compactOpenPlancherel_integral m W), fourier_hermitianFlip m n F (compactOpenPlancherel_integral m W)]
    apply Lp.ext
    filter_upwards [hq,hreal,phaseUnitary_ae n _ (evalInv_measurable a) (conjugateLp n (F f)),conjugateLp_ae n (F f)] with χ hh he hp hc
    change conj (compactOpenKD m W b (kernelToHS b K) (x,χ)) = _ at he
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
end Spriet
