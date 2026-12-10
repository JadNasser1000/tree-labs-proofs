module
public import Spriet.FourierKDSupport
public import Spriet.CompactOpenSeparation
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ComplexConjugate Topology
namespace Spriet
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
variable (m : Measure G) [m.IsHaarMeasure] (n : Measure (G →ₜ* Circle)) [n.IsHaarMeasure]

/-- A continuous real coordinate with nonopen kernel forces the whole incidence set
to be product-Haar null, for every dual Haar scaling. -/
theorem realHom_incidence_null (f : Additive G →+ ℝ)
    (hc : Continuous (fun g : G => f (Additive.ofMul g)))
    (ho : ¬ IsOpen {g : G | f (Additive.ofMul g) = 0}) :
    ∀ᵐ z ∂m.prod n, z.2 z.1 ≠ 1 := by
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  let : SecondCountableTopology (G →ₜ* Circle) := (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  let K : Subgroup G := { carrier := {g | f (Additive.ofMul g) = 0}, one_mem' := f.map_zero,
                          mul_mem' := fun ha hb => (map_add f _ _).trans ((congrArg₂ (·+·) ha hb).trans (add_zero _)),
                          inv_mem' := fun ha => (map_neg f _).trans ((congrArg Neg.neg ha).trans neg_zero) }
  have hk : IsClosed (K : Set G) := isClosed_eq hc continuous_const
  have hz : m (K : Set G) = 0 := by
    by_contra h
    exact ho (subgroup_isOpen_of_haar_pos m K hk.measurableSet (pos_iff_ne_zero.mpr h))
  have hclosed : IsClosed {z : G × (G →ₜ* Circle) | z.2 z.1 = 1} := isClosed_eq (continuous_eval.comp continuous_swap) continuous_const
  apply (Measure.ae_prod_iff_ae_ae hclosed.measurableSet.compl).mpr
  filter_upwards [show ∀ᵐ g ∂m, g ∉ K from by
    rw [ae_iff]
    simpa only [Classical.not_not] using (show m {a | a ∈ K} = 0 from hz)] with g hg
  let ev : (G →ₜ* Circle) →* Circle := { toFun := fun χ => χ g, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have he : IsClosed (ev.ker : Set (G →ₜ* Circle)) := isClosed_eq (continuous_eval_const g) continuous_const
  rw [ae_iff]
  simp only [Classical.not_not]
  change n (ev.ker : Set (G →ₜ* Circle)) = 0
  by_contra h
  have hop := subgroup_isOpen_of_haar_pos n ev.ker he.measurableSet (pos_iff_ne_zero.mpr h)
  let l : Additive G →+ ℝ :=
    { toFun := fun t => f t / f (Additive.ofMul g)
      map_zero' := by simp
      map_add' := fun x y => by simp [add_div] }
  exact eval_kernel_not_open_of_real_hom g l (hc.div_const _) (div_self hg) hop

/-- The nonzero Euclidean coordinate on ℝ × H gives the hypothesis directly. -/
theorem realFactor_incidence_null {H : Type*} [CommGroup H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [SecondCountableTopology H] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace ((Multiplicative ℝ × H) →ₜ* Circle)] [BorelSpace ((Multiplicative ℝ × H) →ₜ* Circle)]
    (μ : Measure (Multiplicative ℝ × H)) [μ.IsHaarMeasure]
    (ν : Measure ((Multiplicative ℝ × H) →ₜ* Circle)) [ν.IsHaarMeasure] :
    ∀ᵐ z ∂μ.prod ν, z.2 z.1 ≠ 1 := by
  let f : Additive (Multiplicative ℝ × H) →+ ℝ :=
    { toFun := fun z => z.toMul.1.toAdd, map_zero' := rfl, map_add' := fun _ _ => rfl }
  apply realHom_incidence_null μ ν f (show Continuous (fun z : Multiplicative ℝ × H => z.1.toAdd) from continuous_fst)
  intro ho
  have h : IsOpen ({0} : Set ℝ) := ho.preimage (show Continuous (fun t : ℝ => (Multiplicative.ofAdd t,(1 : H))) from continuous_id.prodMk continuous_const)
  exact not_isOpen_singleton 0 h

/-- For any concrete Plancherel realization on the actual dual, null incidence forces
each self-adjoint KD-real Hilbert–Schmidt operator to vanish. -/
theorem kdReal_eq_zero_of_incidence_null {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 m))
    (F : Lp ℂ 2 m ≃ₗᵢ[ℂ] Lp ℂ 2 n)
    (hInt : ∀ f : Lp ℂ 2 m, Integrable (fun t => f t) m → F f =ᵐ[n] groupFourierIntegral m f)
    (hnull : ∀ᵐ z ∂m.prod n, z.2 z.1 ≠ 1) (A : HSOperators m b) :
    letI : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
    letI : SecondCountableTopology (G →ₜ* Circle) := (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
    IsSelfAdjoint (hsUnderlying b A) →
    (∀ᵐ z ∂m.prod n, conj (fourierOperatorKD m b n F A z) = fourierOperatorKD m b n F A z) → A = 0 := by
  let : LocallyCompactSpace (G →ₜ* Circle) := inferInstanceAs (LocallyCompactSpace (PontryaginDual G))
  let : SecondCountableTopology (G →ₜ* Circle) := (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).secondCountableTopology
  intro hs hr
  let X := operatorCharacteristic m b n F
  apply X.injective
  rw [map_zero]
  apply Lp.ext
  filter_upwards [hnull,fourierKD_characteristic_support m b n F hInt A hs hr,Lp.coeFn_zero ℂ 2 (m.prod n)] with z hz hh h₀
  exact (hh hz).trans h₀.symm

end Spriet
