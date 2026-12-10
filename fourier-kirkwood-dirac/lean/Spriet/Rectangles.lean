module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.Algebra.OpenSubgroup

@[expose] public section

open Set Filter MeasureTheory
open scoped ComplexConjugate Pointwise Topology

namespace Spriet

/-- Almost every point of a measurable incidence belongs to a positive-mass horizontal fiber. -/
theorem ae_positive_horizontal_fiber {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    {s : Set (X × Y)} (hs : MeasurableSet s) :
    ∀ᵐ z ∂μ.prod ν, z ∈ s → 0 < μ ((fun x => (x, z.2)) ⁻¹' s) := by
  let mass := fun y => μ ((fun x => (x, y)) ⁻¹' s)
  have hm : Measurable mass := measurable_measure_prodMk_right hs
  let bad := s ∩ Prod.snd ⁻¹' {y | mass y = 0}
  have hbad : MeasurableSet bad :=
    hs.inter (measurable_snd (measurableSet_eq_fun hm measurable_const))
  have hn : (μ.prod ν) bad = 0 := by
    rw [Measure.prod_apply_symm hbad]
    apply lintegral_eq_zero_of_ae_eq_zero
    apply Eventually.of_forall
    intro y
    by_cases hy : mass y = 0
    · simp [bad, hy, mass] at *
    · simp [bad, hy]
  filter_upwards [compl_mem_ae_iff.mpr hn] with z hz hzs
  exact pos_iff_ne_zero.mpr fun he => hz ⟨hzs, he⟩

/-- Steinhaus turns a positive Haar-mass subgroup into an open subgroup. -/
theorem subgroup_isOpen_of_haar_pos {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegular] (H : Subgroup G)
    (hm : MeasurableSet (H : Set G)) (hp : 0 < μ (H : Set G)) :
    IsOpen (H : Set G) := by
  apply H.isOpen_of_mem_nhds (g := 1)
  have h := Measure.div_mem_nhds_one_of_haar_pos μ (H : Set G) hm hp
  apply mem_of_superset h
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact H.div_mem ha hb

/-- The Fourier coefficient on an inversion-invariant Haar rectangle is real. -/
theorem fourierCoefficient_real {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableInv G] (μ : Measure G) [μ.IsInvInvariant] (χ : G →* Circle)
    (h : G → ℂ) (hs : ∀ᵐ x ∂μ, h x⁻¹ = conj (h x)) :
    conj (∫ x, conj (χ x : ℂ) * h x ∂μ) = ∫ x, conj (χ x : ℂ) * h x ∂μ := by
  rw [← integral_conj]
  calc
    _ = ∫ x, conj (χ x⁻¹ : ℂ) * h x⁻¹ ∂μ := by
      apply integral_congr_ae
      filter_upwards [hs] with x hx
      rw [map_inv, Circle.coe_inv_eq_conj, hx, map_mul, Complex.conj_conj]
    _ = _ := integral_inv_eq_self (fun x => conj (χ x : ℂ) * h x) μ

/-- On the union of all compact open subgroups, almost every incidence point is in a
compact-open annihilator rectangle. The frequency measure can be any s-finite Borel measure. -/
theorem ae_incidence_rectangle_on_compact_opens {G : Type*} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (G →ₜ* Circle)] [BorelSpace (G →ₜ* Circle)]
    (μ : Measure G) [μ.IsHaarMeasure]
    (ν : Measure (G →ₜ* Circle)) [SFinite ν] :
    ∀ᵐ z ∂μ.prod ν, z.2 z.1 = 1 →
      (∃ V : Subgroup G, IsCompact (V : Set G) ∧ IsOpen (V : Set G) ∧ z.1 ∈ V) →
      ∃ U : Subgroup G, IsCompact (U : Set G) ∧ IsOpen (U : Set G) ∧ z.1 ∈ U ∧
        ∀ u ∈ U, z.2 u = 1 := by
  let s : Set (G × (G →ₜ* Circle)) := {z | z.2 z.1 = 1}
  have heval : Continuous (fun z : G × (G →ₜ* Circle) => z.2 z.1) :=
    continuous_eval.comp continuous_swap
  have hs : MeasurableSet s := (isClosed_eq heval continuous_const).measurableSet
  filter_upwards [ae_positive_horizontal_fiber μ ν hs] with z hz hinc hcompact
  obtain ⟨V, hc, ho, hx⟩ := hcompact
  let K := z.2.toMonoidHom.ker
  have hkc : IsClosed (K : Set G) := isClosed_eq z.2.continuous continuous_const
  have hko := subgroup_isOpen_of_haar_pos μ K hkc.measurableSet (hz hinc)
  exact ⟨V ⊓ K, hc.inter_right hkc, ho.inter hko, ⟨hx, hinc⟩, fun _ hu => hu.2⟩

end Spriet
