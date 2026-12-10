module
public import Spriet.CompactOpenFourier
public import Spriet.KernelAdjoint
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
@[expose] public section
noncomputable section
open MeasureTheory Set Filter PontryaginDual
open scoped ComplexConjugate ENNReal
namespace Spriet
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable (m : Measure G) [m.IsHaarMeasure] (n : Measure (G →ₜ* Circle))
  (F : Lp ℂ 2 m ≃ₗᵢ[ℂ] Lp ℂ 2 n)
  (hF : ∀ f : Lp ℂ 2 m, Integrable (fun t => f t) m → F f =ᵐ[n] groupFourierIntegral m f)

def conjugateLp {X : Type*} [MeasurableSpace X] (p : Measure X) :
    Lp ℂ 2 p →L[ℝ] Lp ℂ 2 p := Complex.conjCLE.toContinuousLinearMap.compLpL 2 p

theorem conjugateLp_ae {X : Type*} [MeasurableSpace X] (p : Measure X) (f : Lp ℂ 2 p) :
    conjugateLp p f =ᵐ[p] fun x => conj (f x) :=
  Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL f

def translateL2 (a : G) : Lp ℂ 2 m →ₗᵢ[ℂ] Lp ℂ 2 m :=
  Lp.compMeasurePreservingₗᵢ (p := 2) (E := ℂ) ℂ (fun t => a⁻¹*t) (measurePreserving_mul_left m a⁻¹)

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)] in
theorem translateL2_ae (a : G) (f : Lp ℂ 2 m) :
    translateL2 m a f =ᵐ[m] mtranslate a f := Lp.coeFn_compMeasurePreserving _ _

theorem simpleL2_integrable {X : Type*} [MeasurableSpace X] (p : Measure X)
    (v : Lp.simpleFunc ℂ 2 p) : Integrable (fun t => (v : Lp ℂ 2 p) t) p :=
  ((SimpleFunc.memLp_iff_integrable (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp (Lp.simpleFunc.memLp v)).congr (Lp.simpleFunc.toSimpleFunc_eq_toFun v)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem evalInv_measurable (a : G) :
    Measurable (fun χ : G →ₜ* Circle => ((χ a)⁻¹ : Circle) |> (↑· : Circle → ℂ)) :=
  (continuous_subtype_val.comp (continuous_eval_const a).inv).measurable

include hF in
theorem fourier_translateL2 (a : G) (f : Lp ℂ 2 m) :
    F (translateL2 m a f) = phaseUnitary n (fun χ => (χ a)⁻¹) (evalInv_measurable a) (F f) := by
  refine (Lp.simpleFunc.denseRange (E := ℂ) (μ := m) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).induction_on f
    (isClosed_eq (F.continuous.comp (translateL2 m a).continuous) ((phaseUnitary n _ _).continuous.comp F.continuous)) ?_
  intro v
  let f₀ : Lp ℂ 2 m := v
  have hi := simpleL2_integrable m v
  have htr := translateL2_ae m a f₀
  have hi' := ((measurePreserving_mul_left m a⁻¹).integrable_comp_of_integrable hi).congr htr.symm
  apply Lp.ext
  filter_upwards [hF (translateL2 m a f₀) hi', hF f₀ hi,phaseUnitary_ae n _ (evalInv_measurable a) (F f₀)] with χ ht hf hp
  change F (translateL2 m a f₀) χ = phaseUnitary n _ _ (F f₀) χ
  rw [ht,hp,hf,Circle.coe_inv_eq_conj]
  change fourierTransform m (translateL2 m a f₀) χ = conj (χ a : ℂ) * fourierTransform m f₀ χ
  exact (congrFun (fourierTransform_congr_ae htr) χ).trans (fourierTransform_mtranslate m f₀ a χ)

omit [BorelSpace (G →ₜ* Circle)] in
include hF in
theorem fourier_hermitianFlip (f : Lp ℂ 2 m) :
    F (hermitianFlip m f) = conjugateLp n (F f) := by
  refine (Lp.simpleFunc.denseRange (E := ℂ) (μ := m) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).induction_on f
    (isClosed_eq (F.continuous.comp (hermitianFlip m).continuous) ((conjugateLp n).continuous.comp F.continuous)) ?_
  intro v
  let f₀ : Lp ℂ 2 m := v
  have hi := simpleL2_integrable m v
  have he := hermitianFlip_ae m f₀
  have hi' : Integrable (fun t => hermitianFlip m f₀ t) m :=
    (Complex.conjCLE.integrable_comp_iff.mpr ((Measure.measurePreserving_inv m).integrable_comp_of_integrable hi)).congr he.symm
  apply Lp.ext
  filter_upwards [hF (hermitianFlip m f₀) hi',hF f₀ hi,conjugateLp_ae n (F f₀)] with χ hh hf hc
  change F (hermitianFlip m f₀) χ = conjugateLp n (F f₀) χ
  rw [hh,hc,hf]
  change fourierTransform m (hermitianFlip m f₀) χ = conj (fourierTransform m f₀ χ)
  exact (congrFun (fourierTransform_congr_ae he) χ).trans (fourierTransform_mstar m f₀ χ)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [BorelSpace G] [m.IsHaarMeasure] in
include hF in
theorem fourier_conjugateLp [n.IsInvInvariant] (f : Lp ℂ 2 m) :
    F (conjugateLp m f) = hermitianFlip n (F f) := by
  refine (Lp.simpleFunc.denseRange (E := ℂ) (μ := m) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).induction_on f
    (isClosed_eq (F.continuous.comp (conjugateLp m).continuous) ((hermitianFlip n).continuous.comp F.continuous)) ?_
  intro v
  let f₀ : Lp ℂ 2 m := v
  have hi := simpleL2_integrable m v
  have he := conjugateLp_ae m f₀
  have hi' : Integrable (fun t => conjugateLp m f₀ t) m := (Complex.conjCLE.integrable_comp_iff.mpr hi).congr he.symm
  apply Lp.ext
  filter_upwards [hF (conjugateLp m f₀) hi',(Measure.measurePreserving_inv n).quasiMeasurePreserving.ae (hF f₀ hi),
    hermitianFlip_ae n (F f₀)] with χ hh hf hc
  change F f₀ χ⁻¹ = groupFourierIntegral m f₀ χ⁻¹ at hf
  change F (conjugateLp m f₀) χ = hermitianFlip n (F f₀) χ
  rw [hh,hc,hf]
  change (∫ t, conjugateLp m f₀ t * conj (χ t : ℂ) ∂m) = conj (∫ t, f₀ t * conj (χ⁻¹ t : ℂ) ∂m)
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [he] with t ht
  change conjugateLp m f₀ t * _ = conj (f₀ t * conj (((χ t)⁻¹ : Circle) : ℂ))
  rw [ht,_root_.map_mul,Complex.conj_conj,Circle.coe_inv_eq_conj]
end Spriet
