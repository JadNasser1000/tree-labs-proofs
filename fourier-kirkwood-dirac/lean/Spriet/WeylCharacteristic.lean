module
public import Spriet.WindowHaarKD
public import Mathlib.MeasureTheory.Group.Prod
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate Classical
namespace Spriet
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable (m : Measure G) [m.IsHaarMeasure]

/-- Change from displacement and output coordinates to the input kernel coordinates. -/
def weylShear (z : G × G) : G × G := (z.2/z.1,z.2)

omit [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace G] [IsTopologicalGroup G]
  [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem weylShear_involution (z : G × G) : weylShear (weylShear z) = z := by
  ext <;> simp [weylShear]

theorem weylShear_preserving : MeasurePreserving weylShear (m.prod m) (m.prod m) := by
  have hi := (Measure.measurePreserving_inv m).prod (MeasurePreserving.id m)
  have h := hi.comp (measurePreserving_div_prod m m)
  change MeasurePreserving (fun z : G × G => (z.2/z.1,z.2)) _ _
  simpa only [Function.comp_def, Prod.map_apply, inv_div, id_eq] using h

/-- Pullback by the measure-preserving involution of the two kernel coordinates. -/
def weylShearUnitary : Lp ℂ 2 (m.prod m) ≃ₗᵢ[ℂ] Lp ℂ 2 (m.prod m) := by
  let L := Lp.compMeasurePreservingₗᵢ (p := 2) (E := ℂ) ℂ _ (weylShear_preserving m)
  apply LinearIsometryEquiv.ofSurjective L
  intro K
  refine ⟨L K, ?_⟩
  apply Lp.ext
  have hK := Lp.coeFn_compMeasurePreserving K (weylShear_preserving m)
  have hL := Lp.coeFn_compMeasurePreserving (L K) (weylShear_preserving m)
  filter_upwards [hL,(weylShear_preserving m).quasiMeasurePreserving.ae hK] with z hz hk
  change L (L K) z = K z
  change L (L K) z = L K (weylShear z) at hz
  change L K (weylShear z) = K (weylShear (weylShear z)) at hk
  rw [hz,hk,weylShear_involution]

theorem weylShearUnitary_ae (K : Lp ℂ 2 (m.prod m)) :
    weylShearUnitary m K =ᵐ[m.prod m] fun z => K (z.2/z.1,z.2) :=
  Lp.coeFn_compMeasurePreserving K (weylShear_preserving m)

variable [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 m))
variable (n : Measure (G →ₜ* Circle)) [SFinite n] (F : Lp ℂ 2 m ≃ₗᵢ[ℂ] Lp ℂ 2 n)

/-- Hilbert–Schmidt characteristic transform with Fourier unitary on the actual dual. -/
def operatorCharacteristic : HSOperators m b ≃ₗᵢ[ℂ] Lp ℂ 2 (m.prod n) :=
  ((kernelIsometry b).symm.trans (weylShearUnitary m)).trans (partialKernelUnitary b F)

omit [BorelSpace (G →ₜ* Circle)] in
theorem characteristic_integrable_rows
    (hF : ∀ f : Lp ℂ 2 m, Integrable (fun x => f x) m → F f =ᵐ[n] groupFourierIntegral m f)
    (K : Lp ℂ 2 (m.prod m)) :
    ∀ᵐ g ∂m, Integrable (fun t => K (t/g,t)) m → ∀ᵐ χ ∂n,
      operatorCharacteristic m b n F (kernelToHS b K) (g,χ) = ∫ t, K (t/g,t) * (χ t : ℂ) ∂m := by
  let L := weylShearUnitary m K
  have h := partialFourier_integrable_rows b F hF L
  filter_upwards [h, Measure.ae_ae_of_ae_prod (weylShearUnitary_ae m K)] with g hg hk
  intro hi
  have he : (fun t => L (g,t)) =ᵐ[m] fun t => K (t/g,t) := hk
  have hh := hg (hi.congr he.symm)
  filter_upwards [hh] with χ hχ
  change partialKernelUnitary b F (weylShearUnitary m ((kernelIsometry b).symm (kernelIsometry b K))) (g,χ) = _
  rw [LinearIsometryEquiv.symm_apply_apply, show partialKernelUnitary b F (weylShearUnitary m K) (g,χ) = _ from hχ]
  exact integral_congr_ae (he.mono fun t ht => congrArg (fun z : ℂ => z*(χ t : ℂ)) ht)

omit [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace G] [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)] in
theorem weyl_translate_preserving (g : G) : MeasurePreserving (fun t : G => t/g) m m := by
  simpa only [div_eq_mul_inv, mul_comm] using measurePreserving_mul_left m g⁻¹

/-- The Weyl action in the order modulation after translation, on actual L² vectors. -/
def weylAction (g : G) (χ : G →ₜ* Circle) (u : Lp ℂ 2 m) : Lp ℂ 2 m :=
  phaseLp m χ (continuous_subtype_val.comp χ.continuous).measurable
    (Lp.compMeasurePreserving _ (weyl_translate_preserving m g) u)

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)] in
theorem weylAction_ae (g : G) (χ : G →ₜ* Circle) (u : Lp ℂ 2 m) :
    weylAction m g χ u =ᵐ[m] fun t => (χ t : ℂ) * u (t/g) := by
  filter_upwards [phaseLp_ae m χ (continuous_subtype_val.comp χ.continuous).measurable
    (Lp.compMeasurePreserving _ (weyl_translate_preserving m g) u),
    Lp.coeFn_compMeasurePreserving u (weyl_translate_preserving m g)] with t hv ht
  exact hv.trans (congrArg ((χ t : ℂ) * ·) ht)

omit [BorelSpace (G →ₜ* Circle)] in
theorem characteristic_rankOne
    (hF : ∀ f : Lp ℂ 2 m, Integrable (fun x => f x) m → F f =ᵐ[n] groupFourierIntegral m f)
    (u v : Lp ℂ 2 m) :
    ∀ᵐ g ∂m, ∀ᵐ χ ∂n, operatorCharacteristic m b n F (kernelToHS b (rankKernel u v)) (g,χ) =
      inner ℂ v (weylAction m g χ u) := by
  have h := characteristic_integrable_rows m b n F hF (rankKernel u v)
  have hK := (weylShear_preserving m).quasiMeasurePreserving.ae (rankKernel_ae u v)
  filter_upwards [h, Measure.ae_ae_of_ae_prod hK] with g hg hk
  have he : (fun t => rankKernel u v (t/g,t)) =ᵐ[m] fun t => u (t/g) * conj (v t) := hk
  have hu := (Lp.memLp u).comp_measurePreserving (weyl_translate_preserving m g)
  have hv : MemLp (fun t => conj (v t)) 2 m :=
    (Lp.memLp v).of_le (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
      (Filter.Eventually.of_forall fun t => by simp)
  have hi : Integrable (fun t => u (t/g) * conj (v t)) m := hu.integrable_mul hv
  filter_upwards [hg (hi.congr he.symm)] with χ hχ
  rw [hχ, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he,weylAction_ae m g χ u] with t ht hw
  simp [RCLike.inner_apply,ht,hw]
  ring
end Spriet
