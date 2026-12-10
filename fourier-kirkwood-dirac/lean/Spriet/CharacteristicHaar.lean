module
public import Spriet.WeylCharacteristic
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate Classical
namespace Spriet
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable (m : Measure G) [m.IsHaarMeasure] (U : Subgroup G)
  (hc : IsCompact (U : Set G)) (ho : IsOpen (U : Set G))
variable {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 m))
variable (n : Measure (G →ₜ* Circle)) [SFinite n] (F : Lp ℂ 2 m ≃ₗᵢ[ℂ] Lp ℂ 2 n)

omit [T2Space G] [SecondCountableTopology G] in
/-- Weyl matrix coefficient of the normalized actual Haar vector, at every phase point. -/
theorem windowHaar_weyl (a g : G) (η χ : G →ₜ* Circle) :
    let v := windowHaarPacket m U hc ho a η
    inner ℂ v (weylAction m g χ v) =
      if g ∈ U ∧ χ ∈ dualWindow U then (χ a : ℂ) * conj (η g : ℂ) else 0 := by
  intro v
  let t : ℝ := (Real.sqrt (m.real U))⁻¹
  let p := rawPacket U (a,η)
  have hM : 0 < m.real U := lt_of_le_of_ne measureReal_nonneg (compact_open_volume_ne_zero m U hc ho).symm
  have ht : (t : ℂ)^2 = (m.real U : ℂ)⁻¹ := by
    exact_mod_cast (show t^2 = (m.real U)⁻¹ by rw [show t = _ from rfl, inv_pow, Real.sq_sqrt hM.le])
  have hp : v =ᵐ[m] fun x => (t : ℂ) * p x := windowHaarPacket_ae m U hc ho a η
  have hh := (weyl_translate_preserving m g).quasiMeasurePreserving.ae hp
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ x, (t : ℂ)^2 * (conj (p x) * (χ x : ℂ) * p (g⁻¹*x)) ∂m := by
      apply integral_congr_ae
      filter_upwards [hp,hh,weylAction_ae m g χ v] with x hx hx' hw
      change v (x/g) = (t : ℂ) * p (x/g) at hx'
      rw [RCLike.inner_apply,hw,hx,hx',map_mul,Complex.conj_ofReal]
      rw [div_eq_mul_inv, mul_comm x g⁻¹]
      ring
    _ = _ := by
      rw [integral_const_mul,ht,mul_comm,← div_eq_mul_inv]
      exact haar_vector_coefficient m U ho.measurableSet (compact_open_volume_ne_zero m U hc ho)
        a g η.toMonoidHom χ.toMonoidHom

/-- The normalized projector maps to the actual rectangle character for every compact-open U,
including windows different from the one used to construct a Fourier realization. -/
theorem characteristic_haar_rectangle
    (hF : ∀ f : Lp ℂ 2 m, Integrable (fun x => f x) m → F f =ᵐ[n] groupFourierIntegral m f)
    (a : G) (η : G →ₜ* Circle) :
    let v := windowHaarPacket m U hc ho a η
    operatorCharacteristic m b n F (kernelToHS b (rankKernel v v)) =ᵐ[m.prod n]
      fun z => if z.1 ∈ U ∧ z.2 ∈ dualWindow U then (z.2 a : ℂ) * conj (η z.1 : ℂ) else 0 := by
  intro v
  let A := kernelToHS b (rankKernel v v)
  let D := operatorCharacteristic m b n F A
  have hs : MeasurableSet {z : G × (G →ₜ* Circle) | z.1 ∈ U ∧ z.2 ∈ dualWindow U} :=
    (ho.measurableSet.preimage measurable_fst).inter ((dualWindow_isOpen U hc).measurableSet.preimage measurable_snd)
  let P := fun z : G × (G →ₜ* Circle) => if z.1 ∈ U ∧ z.2 ∈ dualWindow U then (z.2 a : ℂ) * conj (η z.1 : ℂ) else 0
  have hP : Measurable P :=
    Measurable.ite hs (((continuous_subtype_val.comp (continuous_eval_const a)).measurable.comp measurable_snd).mul
      ((Complex.continuous_conj.comp (continuous_subtype_val.comp η.continuous)).measurable.comp measurable_fst)) measurable_const
  have hD : Measurable (fun z => D z) := (Lp.stronglyMeasurable D).measurable
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hD hP)).mpr
  filter_upwards [characteristic_rankOne m b n F hF v v] with g hg
  filter_upwards [hg] with χ hχ
  exact hχ.trans (windowHaar_weyl m U hc ho a g η χ)

end Spriet
